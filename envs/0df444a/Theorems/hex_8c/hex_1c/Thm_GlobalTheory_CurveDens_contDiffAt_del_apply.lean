-- Prove2me | Theorems.hex_8c.hex_1c.Thm_GlobalTheory_CurveDens_contDiffAt_del_apply
-- name    : GlobalTheory.CurveDens.contDiffAt_del_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:12:01.025395+00:00
-- url     : https://prove2.me/theorems/8c1c8fc1-be5e-509b-b5a4-8325baae6417
-- title:
--   Curve Dens: cont Diff At del apply
-- statement:
--   The Curve Dens construction uses the cont Diff At del apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtDelApply.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtDelApply.lean#L20-L29

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_82.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtDelApply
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.CurveDens.contDiffAt_del_apply {q : E → ℂ} {z : E} (hq : ContDiffAt ℝ 2 q z) (ξ : E) :
    ContDiffAt ℝ 1 (fun x => del q x ξ) z ∧ ContDiffAt ℝ 1 (fun x => dbar q x ξ) z := by sorry
