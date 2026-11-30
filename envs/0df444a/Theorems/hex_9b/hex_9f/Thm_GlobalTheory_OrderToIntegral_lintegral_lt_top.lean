-- Prove2me | Theorems.hex_9b.hex_9f.Thm_GlobalTheory_OrderToIntegral_lintegral_lt_top
-- name    : GlobalTheory.OrderToIntegral.lintegral_lt_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:17.891342+00:00
-- url     : https://prove2.me/theorems/9b9f4cce-62b3-5d5d-bc28-ca86068a57e6
-- title:
--   Order To Integral: lintegral lt top
-- statement:
--   The Order To Integral construction uses the lintegral lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/NormLeOfDet.lean#L67-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/NormLeOfDet.lean#L67-L116

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.OrderToIntegral
open Filter Metric

theorem GlobalTheory.OrderToIntegral.lintegral_lt_top {n : ℕ} (hn : 0 < n) {g : V n → ℂ} {S : V n → ℝ} {a : ℕ} {c : ℝ}
    (hc : 0 < c) (hS : ∀ᶠ z in 𝓝 (0 : V n), c * ‖z‖ ^ 2 ≤ S z)
    (hg : g =O[𝓝 0] fun z => ‖z‖ ^ a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∫⁻ z in ball (0 : V n) ρ,
      ENNReal.ofReal (‖g z‖ ^ 2 * S z ^ (-((a : ℝ) + (n : ℝ) - 1 / 2))) < ⊤ := by sorry
