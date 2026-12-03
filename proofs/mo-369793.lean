import OMAStatements.S_mo_369793

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  rcases s with ⟨⟨x, y⟩, previous⟩
  change ((f x y, g previous.1 previous.2), (x, y)) = ((x, y), previous) ↔
    previous = (x, y) ∧ f x y = x ∧ g x y = y
  constructor
  · intro h
    have same : (x, y) = previous := congrArg Prod.snd h
    subst previous
    exact ⟨rfl, congrArg (fun z => z.1.1) h, congrArg (fun z => z.1.2) h⟩
  · rintro ⟨rfl, hx, hy⟩
    simp [hx, hy]
