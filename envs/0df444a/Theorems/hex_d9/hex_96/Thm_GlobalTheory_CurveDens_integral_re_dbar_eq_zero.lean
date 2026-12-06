-- Prove2me | Theorems.hex_d9.hex_96.Thm_GlobalTheory_CurveDens_integral_re_dbar_eq_zero
-- name    : GlobalTheory.CurveDens.integral_re_dbar_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:42.558347+00:00
-- url     : https://prove2.me/theorems/d996b756-8df0-5055-8754-945b31d3784d
-- title:
--   Curve Dens: integral re dbar eq zero
-- statement:
--   The Curve Dens construction uses the integral re dbar eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityGlueingUnderTransition.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityGlueingUnderTransition.lean#L35-L53

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_38.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDensityOfTransitionStatement
import Definitions.hex_7c.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IntegralFderivApplyEqZero
import Definitions.hex_11.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityGlueingUnderTransition
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens

theorem GlobalTheory.CurveDens.integral_re_dbar_eq_zero {n : ℕ} {F : ReciprocityTheory.L2DbarEstimates.V n → ℂ} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (u : ReciprocityTheory.L2DbarEstimates.V n) :
    Integrable (fun v => (dbar F v u).re) ∧ ∫ v, (dbar F v u).re = 0 := by sorry
