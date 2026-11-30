-- Prove2me | Theorems.hex_5f.hex_e1.Thm_GlobalTheory_L2Kaehler_hypotheses_flat
-- name    : GlobalTheory.L2Kaehler.hypotheses_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:40:34.256127+00:00
-- url     : https://prove2.me/theorems/5fe19c1c-5620-55cb-b24b-820ddfbffdf7
-- title:
--   L2 Kaehler: hypotheses flat
-- statement:
--   The L2 Kaehler construction uses the hypotheses flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L330-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L330-L345

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
open ReciprocityTheory.L2DbarEstimates.Y.ExponentialProfileBounds

theorem GlobalTheory.L2Kaehler.hypotheses_flat (c : Fin n → ℂ) :
    IsKaehler (atlas n) (fun _ _ => 1) ∧ IsComplete (atlas n) (fun _ _ => 1) ∧
    (atlas n).SmoothFn (fun x => ‖x‖ ^ 2) ∧
    (∀ i y, y ∈ ((atlas n).chart i).source → ∀ ξ : Fin n → ℂ,
      1 * herm 1 ξ ≤ (atlas n).leviAt i (fun x => (atlas n).ph 0 i x + ‖x‖ ^ 2) y ξ) ∧
    IsForm (atlas n) 0 (fun _ _ => c) ∧ IsDbarClosed (atlas n) (fun _ _ => c) ∧
    ∫⁻ y, ENNReal.ofReal (formNsq (atlas n) (fun _ _ => 1) 0 (fun _ _ => c) y *
      Real.exp (-‖y‖ ^ 2)) ∂(atlas n).mu < ⊤ := by sorry
