import OMAStatements.S_mo_456404

open OMA.S_mo_456404

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  rintro k ⟨a, b, u⟩ ⟨c, d, w⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [pairing, reflect] <;> ring
