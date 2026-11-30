-- Prove2me | Theorems.hex_9d.hex_bc.Thm_GlobalTheory_minkowski_det_bound_gram_of_det_ne_zero
-- name    : GlobalTheory.minkowski_det_bound_gram_of_det_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:11:06.919106+00:00
-- url     : https://prove2.me/theorems/9dbc1ade-b8d8-4d76-971d-9cb854cefd0a
-- title:
--   Global Theory: minkowski det bound gram of det ne zero
-- statement:
--   The Global Theory construction uses the minkowski det bound gram of det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MinkowskiDetBoundGramOfDetNeZero.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MinkowskiDetBoundGramOfDetNeZero.lean#L8-L44

import Mathlib
import Definitions.hex_0d.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TransferenceA
import Definitions.hex_31.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MinkowskiDetBoundGramOfDetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.minkowski_det_bound_gram_of_det_ne_zero (m : ℕ) (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ z : Fin m → ℤ, z ≠ 0 → a ≤ (fun i => (z i : ℝ)) ⬝ᵥ (B * Bᵀ) *ᵥ (fun i => (z i : ℝ))) :
    a ^ m ≤ (m : ℝ) ^ m * (B * Bᵀ).det := by sorry
