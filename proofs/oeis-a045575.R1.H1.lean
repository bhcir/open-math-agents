import OMAReductions.R_oeis_a045575_R1

-- Step oeis-a045575.R1.H1: hypothesis H1 of reduction oeis-a045575.R1
-- Credit: @bhcir
-- H1 := ∀ d x y : ℕ, 11 < d → d ≤ 30 → 1 < x → 1 < y →     y ^ x ≤ x ^ y →     10 ^ (d - 1) ≤ x ^ y - y ^ x →     x ^ y - y ^ x < 10 ^ d →     x ^ y - y ^ x ≤ 10 ^ d - d ^ 10

-- If the larger input reaches 128, the two powers already differ by at least 10^30.
namespace BoundedPowerDifference

private theorem stepThree {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) :
    (b+1)^a ≤ 3*b^a := by
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have hA : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h1 : (b:ℝ)+1 ≤ Real.exp ((b:ℝ)⁻¹)*b := calc
    _ = ((b:ℝ)⁻¹+1)*b := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hB.le
  have hExp : (Real.exp ((b:ℝ)⁻¹))^a ≤ 3 := by
    rw [← Real.exp_nat_mul]
    apply le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
    rw [← div_eq_mul_inv]
    exact (div_le_one hB).mpr hA
  have hreal : ((b:ℝ)+1)^a ≤ 3*(b:ℝ)^a := calc
    _ ≤ (Real.exp ((b:ℝ)⁻¹)*b)^a := pow_le_pow_left₀ (by positivity) h1 _
    _ = (Real.exp ((b:ℝ)⁻¹))^a*(b:ℝ)^a := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hExp (by positivity)
  exact_mod_cast hreal

private theorem stepBase {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hab : a ≤ b) :
    (b+1)^a ≤ a*b^a := by
  by_cases h : 3 ≤ a
  · exact (stepThree (by omega) hab).trans (Nat.mul_le_mul_right _ h)
  · have heq : a = 2 := by omega
    subst a
    nlinarith [Nat.mul_le_mul_left b hb]

private theorem twiceSmall {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hb : 128 ≤ b) :
    2*b^a ≤ a^b := by
  have advance (m : ℕ) (hm : 3 ≤ m) (ham : a ≤ m) (h : 2*m^a ≤ a^m) :
      2*(m+1)^a ≤ a^(m+1) := calc
    _ ≤ 2*(a*m^a) := Nat.mul_le_mul_left 2 (stepBase ha hm ham)
    _ = a*(2*m^a) := by ring
    _ ≤ a*a^m := Nat.mul_le_mul_left a h
    _ = _ := by rw [pow_succ, mul_comm]
  by_cases h : 6 ≤ a
  · have start : 2*(a+1)^a ≤ a^(a+1) := calc
      _ ≤ 2*(3*a^a) := Nat.mul_le_mul_left _ (stepThree (by omega) le_rfl)
      _ = 6*a^a := by ring
      _ ≤ a*a^a := Nat.mul_le_mul_right _ h
      _ = _ := by rw [pow_succ, mul_comm]
    have all (m : ℕ) (hm : a+1 ≤ m) : 2*m^a ≤ a^m := by
      induction m, hm using Nat.le_induction with
      | base => exact start
      | succ m hm ih => exact advance m (by omega) (by omega) ih
    exact all b (by omega)
  · have hs : a ≤ 5 := by omega
    have start : 2*128^a ≤ a^128 := by interval_cases a <;> decide +kernel
    have all (m : ℕ) (hm : 128 ≤ m) : 2*m^a ≤ a^m := by
      induction m, hm using Nat.le_induction with
      | base => exact start
      | succ m hm ih => exact advance m (by omega) (by omega) ih
    exact all b hb

theorem separated {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hb : 128 ≤ b) :
    b^a + 10^30 ≤ a^b := by
  have h₁ := twiceSmall ha hab hb
  have h₂ : 2*10^30 ≤ a^b := calc
    _ ≤ (2:ℕ)^128 := by decide +kernel
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
    _ ≤ _ := Nat.pow_le_pow_left ha b
  omega

private def permitted (x y : ℕ) : Bool :=
  let z := x^y - y^x
  (List.range 19).all fun j =>
    let d := j+12
    decide (z < 10^d → z ≤ 10^d-d^10)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked :
    (List.range 128).all (fun x => (List.range 128).all (fun y => permitted x y)) = true := by
  decide +kernel

theorem bounded (d x y : ℕ) (hlo : 11 < d) (hhi : d ≤ 30) (hx : 1 < x) (hy : 1 < y)
    (horder : y^x ≤ x^y) (hlower : 10^(d-1) ≤ x^y-y^x) (hupper : x^y-y^x < 10^d) :
    x^y-y^x ≤ 10^d-d^10 := by
  have pos : 0 < x^y-y^x := lt_of_lt_of_le (Nat.pow_pos (by decide)) hlower
  have hmax : x^y-y^x < 10^30 := lt_of_lt_of_le hupper (Nat.pow_le_pow_right (by decide) hhi)
  have bounds : x < 128 ∧ y < 128 := by
    rcases lt_trichotomy x y with h | h | h
    · by_contra! H
      have L := separated hx h (by omega)
      omega
    · subst y
      omega
    · by_contra! H
      have L := separated hy h (by omega)
      omega
  have ex := List.all_eq_true.mp checked x (List.mem_range.mpr bounds.1)
  have ey := List.all_eq_true.mp ex y (List.mem_range.mpr bounds.2)
  dsimp only [permitted] at ey
  have ej := List.all_eq_true.mp ey (d-12) (List.mem_range.mpr (by omega))
  have hd : d-12+12=d := by omega
  have eh : decide (x^y-y^x < 10^d → x^y-y^x ≤ 10^d-d^10) = true := by
    change decide (x^y-y^x < 10^(d-12+12) →
      x^y-y^x ≤ 10^(d-12+12)-(d-12+12)^10) = true at ej
    simpa only [hd] using ej
  exact (of_decide_eq_true eh) hupper

end BoundedPowerDifference

theorem OMA.solution : OMA.R_oeis_a045575_R1.H1 := by
  exact BoundedPowerDifference.bounded
