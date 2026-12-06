-- Prove2me | Theorems.hex_99.hex_cc.Thm_GlobalTheory_CurveDens_differentiableAt_del_apply_of_contDiffAt_two
-- name    : GlobalTheory.CurveDens.differentiableAt_del_apply_of_contDiffAt_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:11:50.873634+00:00
-- url     : https://prove2.me/theorems/99ccb87a-b1d9-5eec-93b6-6afe41ab8e28
-- title:
--   Curve Dens: differentiable At del apply of cont Diff At two
-- statement:
--   The Curve Dens construction uses the differentiable At del apply of cont Diff At two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAngleFormReEq.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAngleFormReEq.lean#L61-L66

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveDens
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.CurveDens.differentiableAt_del_apply_of_contDiffAt_two {f : E → ℂ} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (w : E) : DifferentiableAt ℝ (fun x => del f x w) z := by sorry
