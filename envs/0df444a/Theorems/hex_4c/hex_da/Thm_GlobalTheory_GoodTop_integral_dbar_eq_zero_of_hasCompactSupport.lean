-- Prove2me | Theorems.hex_4c.hex_da.Thm_GlobalTheory_GoodTop_integral_dbar_eq_zero_of_hasCompactSupport
-- name    : GlobalTheory.GoodTop.integral_dbar_eq_zero_of_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:55:29.419391+00:00
-- url     : https://prove2.me/theorems/4cdac35e-e66c-5ab6-a2d0-a3d768b1e5f9
-- title:
--   Good Top: integral dbar eq zero of has Compact Support
-- statement:
--   The Good Top construction uses the integral dbar eq zero of has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicDerivCompactSupportEqZero.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicDerivCompactSupportEqZero.lean#L15-L28

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_7c.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IntegralFderivApplyEqZero
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAntiholomorphicDerivCompactSupportEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
noncomputable section
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.integral_dbar_eq_zero_of_hasCompactSupport {n : ℕ} {G : V n → ℂ} (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (u : V n) :
    Integrable (fun v => dbar G v u) ∧ ∫ v, dbar G v u = 0 := by sorry
