-- Prove2me | Theorems.hex_97.hex_2d.Thm_GlobalTheory_T_exists_poincareGoodPatch_outside_open
-- name    : GlobalTheory.T.exists_poincareGoodPatch_outside_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:09.520595+00:00
-- url     : https://prove2.me/theorems/972d6ec1-944d-537f-809e-f27dc829e409
-- title:
--   T: exists poincare Good Patch outside open
-- statement:
--   The T construction uses the exists poincare Good Patch outside open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPoincareGoodPatchOutsideOpenStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPoincareGoodPatchOutsideOpenStatement.lean#L8-L9

import Mathlib
import Definitions.hex_87.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPoincareGoodPatchOutsideOpen
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_fc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPoincareGoodPatchOutsideOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_poincareGoodPatch_outside_open : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ), IsGood E O H → ∀ y ∉ ptsIn X.str σ O, ∃ e S A W c, y ∈ W ∧ GoodPatch E O H e S A W c := by sorry
