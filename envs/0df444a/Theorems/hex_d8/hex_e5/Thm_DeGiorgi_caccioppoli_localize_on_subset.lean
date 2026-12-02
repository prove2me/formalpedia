-- Prove2me | Theorems.hex_d8.hex_e5.Thm_DeGiorgi_caccioppoli_localize_on_subset
-- name    : DeGiorgi.caccioppoli_localize_on_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:46.938064+00:00
-- url     : https://prove2.me/theorems/d8e59c65-3128-5b67-9c93-4b29c4364c79
-- title:
--   De Giorgi: caccioppoli localize on subset
-- statement:
--   Localization step for weighted Caccioppoli on nested sets.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L1018-L1078
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L1018-L1078

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.caccioppoli_localize_on_subset
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t)
    {G v η ζ : α → ℝ} {C_coeff C_grad : ℝ}
    (hs_meas : MeasurableSet s) (ht_meas : MeasurableSet t)
    (hη_eq_one : ∀ x ∈ s, η x = 1)
    (hC_coeff : 0 ≤ C_coeff) (hC_grad : 0 ≤ C_grad)
    (hζ_nonneg : ∀ x ∈ t, 0 ≤ ζ x)
    (hζ_bound : ∀ x ∈ t, ζ x ≤ C_grad)
    (h_weighted :
      ∫ x in t, η x ^ 2 * ‖G x‖ ^ 2 ∂μ ≤
        C_coeff * ∫ x in t, ζ x ^ 2 * |v x| ^ 2 ∂μ)
    (hweighted_int : IntegrableOn (fun x => η x ^ 2 * ‖G x‖ ^ 2) t μ)
    (hzv_int : IntegrableOn (fun x => ζ x ^ 2 * |v x| ^ 2) t μ)
    (hv_sq_int : IntegrableOn (fun x => |v x| ^ 2) t μ) :
    ∫ x in s, ‖G x‖ ^ 2 ∂μ ≤
      C_coeff * C_grad ^ 2 * ∫ x in t, |v x| ^ 2 ∂μ := by sorry
