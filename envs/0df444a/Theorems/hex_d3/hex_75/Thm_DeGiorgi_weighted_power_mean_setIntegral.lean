-- Prove2me | Theorems.hex_d3.hex_75.Thm_DeGiorgi_weighted_power_mean_setIntegral
-- name    : DeGiorgi.weighted_power_mean_setIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:42:05.992478+00:00
-- url     : https://prove2.me/theorems/d37522e8-f2ff-52a0-9fb8-f564474bc5ad
-- title:
--   De Giorgi: weighted power mean set Integral
-- statement:
--   The De Giorgi construction uses the weighted power mean set Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L1224-L1357
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L1224-L1357

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.weighted_power_mean_setIntegral
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s)
    {p : ℝ} (hp : 1 < p)
    {f w : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 ≤ w x)
    (hf_meas : AEMeasurable f (μ.restrict s))
    (hwi : IntegrableOn w s μ)
    (hfpwi : IntegrableOn (fun x => (f x) ^ p * w x) s μ) :
    (∫ x in s, f x * w x ∂μ) ^ p ≤
      (∫ x in s, w x ∂μ) ^ (p - 1) * ∫ x in s, (f x) ^ p * w x ∂μ := by sorry
