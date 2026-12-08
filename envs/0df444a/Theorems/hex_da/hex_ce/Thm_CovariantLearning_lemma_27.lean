-- Prove2me | Theorems.hex_da.hex_ce.Thm_CovariantLearning_lemma_27
-- name    : CovariantLearning.lemma_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:52.574008+00:00
-- url     : https://prove2.me/theorems/dace5203-ff5a-55ea-bf59-d732cd8afcbe
-- title:
--   Lemma 27 — Haar-unitary packing with log|C| ≥ c_H R*
-- statement:
--   **Lemma 27** (Haar-unitary packing), arXiv:2609.39280v1, p. 74. There is a universal `c_H > 0` such that for every finite index set `Λ*` and positive integers `s_λ` (`R* = Σ_λ s_λ²`) some finite set `C ⊆ ×_λ U(s_λ)` has `log|C| ≥ c_H R*` and `Σ_λ s_λ ‖U_λ - V_λ‖²_HS ≥ R*` for all distinct `U, V ∈ C`.
--
--   Differences from the source:
--   - generalization: s_λ = ⌊m_λ/2⌋ for λ ∈ Λ* = {m_λ ≥ 2} → every finite index set and every tuple of positive integers s_λ; reason: the paper's case is an instance; the statement does not depend on how s_λ arose
-- source:
--   arXiv:2609.39280v1, Lemma 27, p. 74

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 27** (Haar-unitary packing), arXiv:2609.39280v1, p. 74. There is a universal
`c_H > 0` such that for every finite index set `Λ*` and positive integers `s_λ`
(`R* = Σ_λ s_λ²`) some finite set `C ⊆ ×_λ U(s_λ)` has `log|C| ≥ c_H R*` and
`Σ_λ s_λ ‖U_λ - V_λ‖²_HS ≥ R*` for all distinct `U, V ∈ C`. -/
theorem lemma_27 :
    ∃ cH : ℝ, 0 < cH ∧ ∀ (Λs : Type) [Fintype Λs] [DecidableEq Λs] (s : Λs → ℕ), (∀ l, 1 ≤ s l) →
      ∃ Cset : Finset (∀ l : Λs, UMat (Fin (s l))),
        cH * (∑ l, (s l : ℝ) ^ 2) ≤ Real.log Cset.card ∧
        ∀ U ∈ Cset, ∀ V ∈ Cset, U ≠ V →
          ∑ l, (s l : ℝ) ^ 2 ≤ ∑ l, (s l : ℝ) *
            hsNorm (((U l : UMat (Fin (s l))) : Matrix (Fin (s l)) (Fin (s l)) ℂ) -
              ((V l : UMat (Fin (s l))) : Matrix (Fin (s l)) (Fin (s l)) ℂ)) ^ 2 := by sorry

end CovariantLearning
