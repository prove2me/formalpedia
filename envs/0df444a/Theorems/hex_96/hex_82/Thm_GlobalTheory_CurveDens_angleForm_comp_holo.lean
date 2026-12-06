-- Prove2me | Theorems.hex_96.hex_82.Thm_GlobalTheory_CurveDens_angleForm_comp_holo
-- name    : GlobalTheory.CurveDens.angleForm_comp_holo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:12:40.098486+00:00
-- url     : https://prove2.me/theorems/9682d2d6-11d9-547f-8d44-2bd107ccbcc8
-- title:
--   Curve Dens: angle Form comp holo
-- statement:
--   The Curve Dens construction uses the angle Form comp holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtDelApply.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtDelApply.lean#L62-L75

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

theorem GlobalTheory.CurveDens.angleForm_comp_holo (n : ℕ) (a a' : E → ℝ) (q : E → ℂ) (ξ z : E) (φ : E → E)
    (hφ : DifferentiableAt ℂ φ z) (ha : DifferentiableAt ℝ a (φ z))
    (ha' : DifferentiableAt ℝ a' (φ z)) (hq : DifferentiableAt ℝ q (φ z))
    (h0 : 0 < a (φ z)) (h0' : 0 < a' (φ z)) :
    angleForm n (fun x => a (φ x)) (fun x => a' (φ x)) (fun x => q (φ x)) ξ z =
      angleForm n a a' q (fderiv ℂ φ z ξ) (φ z) := by sorry
