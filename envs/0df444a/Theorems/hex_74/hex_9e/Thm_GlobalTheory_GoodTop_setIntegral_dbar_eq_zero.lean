-- Prove2me | Theorems.hex_74.hex_9e.Thm_GlobalTheory_GoodTop_setIntegral_dbar_eq_zero
-- name    : GlobalTheory.GoodTop.setIntegral_dbar_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:55:09.731501+00:00
-- url     : https://prove2.me/theorems/749e58df-4329-596e-898a-8802bb73ec6f
-- title:
--   Good Top: set Integral dbar eq zero
-- statement:
--   The Good Top construction uses the set Integral dbar eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicDerivCompactSupportEqZero.lean#L30-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicDerivCompactSupportEqZero.lean#L30-L61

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

theorem GlobalTheory.GoodTop.setIntegral_dbar_eq_zero {n : ℕ} (U K : Set (V n)) (g : V n → ℂ) (ξ : V n)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (h0 : ∀ v ∈ U, v ∉ K → g v = 0) :
    IntegrableOn (fun v => dbar g v ξ) U ∧ ∫ v in U, dbar g v ξ = 0 := by sorry
