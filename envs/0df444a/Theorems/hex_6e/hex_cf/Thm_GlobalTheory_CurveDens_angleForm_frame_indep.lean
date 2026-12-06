-- Prove2me | Theorems.hex_6e.hex_cf.Thm_GlobalTheory_CurveDens_angleForm_frame_indep
-- name    : GlobalTheory.CurveDens.angleForm_frame_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:12:43.45248+00:00
-- url     : https://prove2.me/theorems/6ecfc997-6605-5746-a9d3-5efdc4ed27d9
-- title:
--   Curve Dens: angle Form frame indep
-- statement:
--   The Curve Dens construction uses the angle Form frame indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngleFormFrameIndep.lean#L108-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngleFormFrameIndep.lean#L108-L143

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormFrameIndep
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq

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
open scoped ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory.CurveDens.FrameIndep

theorem GlobalTheory.CurveDens.angleForm_frame_indep (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (n : ℕ) (a a' a₂ a₂' : E → ℝ) (q q₂ f g : E → ℂ)
    (ξ z : E) (ha : DifferentiableAt ℝ a z) (ha' : DifferentiableAt ℝ a' z)
    (hq : DifferentiableAt ℝ q z) (ha0 : 0 < a z) (ha0' : 0 < a' z) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (hf0 : f z ≠ 0) (hg0 : g z ≠ 0)
    (e₂ : a₂ =ᶠ[𝓝 z] fun x => ‖f x‖ ^ 2 * a x) (e₂' : a₂' =ᶠ[𝓝 z] fun x => ‖g x‖ ^ 2 * a' x)
    (eq : q₂ =ᶠ[𝓝 z] fun x => g x * starRingEnd ℂ (f x) * q x) :
    angleForm n a₂ a₂' q₂ ξ z = angleForm n a a' q ξ z := by sorry
