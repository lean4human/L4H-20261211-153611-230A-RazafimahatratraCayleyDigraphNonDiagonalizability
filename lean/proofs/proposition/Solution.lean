-- trureturing-ref: b5d3590b28b4f07397b20c4a9722aee94624b922
import Target
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains

open scoped BigOperators
open D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan
  (GroupPairs cayley_nondiagonalizable)
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
  (adjacencyMatrix generators)

private theorem eigenspaces_span_of_diagonalization {V : Type*} [Fintype V]
    [DecidableEq V] (A P D : Matrix V V ℂ)
    (hP : IsUnit P) (hD : ∀ i j : V, i ≠ j → D i j = 0)
    (hAP : A * P = P * D) :
    (⨆ μ : ℂ, A.mulVecLin.eigenspace μ) = ⊤ := by
  have column_mem (j : V) : (fun i => P i j) ∈ A.mulVecLin.eigenspace (D j j) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change A.mulVec (fun i => P i j) = D j j • (fun i => P i j)
    funext i
    calc
      (A.mulVec (fun k => P k j)) i = (A * P) i j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      _ = (P * D) i j := congrArg (fun M : Matrix V V ℂ => M i j) hAP
      _ = (D j j • (fun k => P k j)) i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · change P i j * D j j = D j j * P i j
          exact mul_comm _ _
        · intro k _ hkj
          rw [hD k j hkj, mul_zero]
        · simp
  have mulVec_mem (x : V → ℂ) : P.mulVec x ∈ ⨆ μ : ℂ, A.mulVecLin.eigenspace μ := by
    have decompose : P.mulVec x = ∑ j : V, x j • (fun i => P i j) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [decompose]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (D j j) (column_mem j))
  obtain ⟨U, rfl⟩ := hP
  let Q : Matrix V V ℂ := ↑(U⁻¹)
  have hPQ : (U : Matrix V V ℂ) * Q = 1 :=
    congrArg (fun W : (Matrix V V ℂ)ˣ => (W : Matrix V V ℂ))
      (show U * U⁻¹ = 1 by simp)
  apply top_unique
  intro x _
  have hx : (U : Matrix V V ℂ).mulVec (Q.mulVec x) = x := by
    calc
      _ = ((U : Matrix V V ℂ) * Q).mulVec x := by rw [Matrix.mulVec_mulVec]
      _ = x := by rw [hPQ, Matrix.one_mulVec]
  rw [← hx]
  exact mulVec_mem (Q.mulVec x)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro F _ _ _ hq
  letI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F % 4 = 3 := by
    simpa only [Nat.card_eq_fintype_card] using hq
  letI : Fintype (GroupPairs F) := Fintype.ofFinite _
  letI : DecidableEq (GroupPairs F) := Classical.decEq _
  -- The row indexed by u uses membership of v * u⁻¹ in the set of generators.
  change ¬ ∃ P D : Matrix (GroupPairs F) (GroupPairs F) ℂ,
    IsUnit P ∧ (∀ i j : GroupPairs F, i ≠ j → D i j = 0) ∧
      adjacencyMatrix (generators F) * P = P * D
  rintro ⟨P, D, hP, hD, hAP⟩
  exact cayley_nondiagonalizable F hcard
    (eigenspaces_span_of_diagonalization (adjacencyMatrix (generators F)) P D hP hD hAP)
