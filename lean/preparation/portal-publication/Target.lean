import Mathlib

open scoped MatrixGroups in
def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] [Finite F],
    Odd (ringChar F) → Nat.card F % 4 = 3 →
    let h : PSL(2, F) :=
      (QuotientGroup.mk' (Subgroup.center (SL(2, F))))
        (Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F))
    let V := PSL(2, F) × PSL(2, F)
    let C : Set V :=
      {c | ∃ x : PSL(2, F), IsConj h x ∧
        (c = (x, x⁻¹) ∨ c = (x, x ^ 2) ∨ c = ((x ^ 2)⁻¹, x⁻¹))}
    let A : Matrix V V ℂ := by
      classical
      exact fun u v => if v * u⁻¹ ∈ C then 1 else 0
    letI : Fintype V := Fintype.ofFinite _
    letI : DecidableEq V := Classical.decEq _
    ¬ ∃ P D : Matrix V V ℂ,
      IsUnit P ∧ (∀ i j : V, i ≠ j → D i j = 0) ∧ A * P = P * D
