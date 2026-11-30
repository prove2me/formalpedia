-- Prove2me | Theorems.hex_87.hex_4a.Thm_GlobalTheory_T_approximation_by_discriminant_multiple
-- name    : GlobalTheory.T.approximation_by_discriminant_multiple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:39:57.44694+00:00
-- url     : https://prove2.me/theorems/874a630f-ab93-4663-9f56-be4bd7729375
-- title:
--   T: approximation by discriminant multiple
-- statement:
--   The T construction uses the approximation by discriminant multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproximationByDiscriminantMultipleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproximationByDiscriminantMultipleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultiple
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultipleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.approximation_by_discriminant_multiple : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ), 1 ≤ j → j < N → ∃ C : ℝ, 0 < C ∧ ∀ (P h : Pol ι N) (vol e : ℝ), 0 < vol → 0 ≤ e → P.IsHomogeneous (dimFl ι N + 1) → h.IsHomogeneous (dimFl ι N + 1) → AntiL j (P - MvPolynomial.C vol * h) → (∀ τ lam, Dom lam → GapZero j τ lam → ev lam h = 0) → (∀ τ, ∀ lam ∈ wallSet (N := N) j τ (1 / (4 * (N : ℝ))), |ev lam P| ≤ e) → ∃ (al be : ι → ℝ) (E : Pol ι N), E.IsHomogeneous (dimFl ι N + 1) ∧ CoefLe E (C * e) ∧ ∀ lam, ev lam P = vol * (ev lam h + ((dimFl ι N : ℝ) + 1) * flagDeg ι N lam * ev lam (invForm j al be)) + ev lam E := by sorry
