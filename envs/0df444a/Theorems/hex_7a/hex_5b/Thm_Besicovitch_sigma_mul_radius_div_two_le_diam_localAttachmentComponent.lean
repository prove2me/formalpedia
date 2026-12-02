-- Prove2me | Theorems.hex_7a.hex_5b.Thm_Besicovitch_sigma_mul_radius_div_two_le_diam_localAttachmentComponent
-- name    : Besicovitch.sigma_mul_radius_div_two_le_diam_localAttachmentComponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:00.766576+00:00
-- url     : https://prove2.me/theorems/7a5b674c-26f6-598f-a1cb-41d6c0c35bd2
-- title:
--   Besicovitch: sigma mul radius div two le diam local Attachment Component
-- statement:
--   A BPC separation forces the local attachment component to have diameter at least
--   `sigma * rho / 2`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ComponentDiameter.lean#L42-L193
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ComponentDiameter.lean#L42-L193

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_b1.hex_a8.Def_Besicovitch_Rectifiability_CompactAttachmentUnion
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Definitions.hex_2e.hex_c8.Def_Besicovitch_Rectifiability_ComponentDiameter
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.sigma_mul_radius_div_two_le_diam_localAttachmentComponent [CompleteSpace E]
    [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] {mu : Measure E}
    {F : Set E} (hF : IsCompact F) {alpha tau sigma gamma : ℝ}
    (halpha : 0 < alpha) (halpha_tau : alpha ≤ tau) (hsigma : 0 ≤ sigma)
    (hsigma_one : sigma < 1) (hsigma_gamma : sigma < gamma) {m : ℕ}
    (huniform : F ⊆ uniformDensitySet mu F gamma m)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hselect : ∀ V ∈ badConvexSets mu F alpha, ∃ W ∈ chosen,
      (V ∩ W).Nonempty ∧ Metric.diam V < 2 * Metric.diam W)
    (hsum : ∑' V : chosen, Metric.ediam (V : Set E) ≠ ∞)
    {z : E} (hzF : z ∈ F) {rho delta : ℝ} (hrho : 0 < rho)
    (hrho_delta : rho < delta)
    (hannulus : ((Metric.ball z rho \ Metric.ball z (sigma * rho / 2)) ∩ F).Nonempty)
    (hpair : ∀ e₁ e₂ : Set E,
      MeasurableSet e₁ → MeasurableSet e₂ →
      e₁.Nonempty → e₂.Nonempty → 0 < setEDist e₁ e₂ →
      setEDist e₁ e₂ < ENNReal.ofReal delta →
      (∀ x ∈ e₁ ∪ e₂, ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
        ENNReal.ofReal (2 * sigma * r) < mu (Metric.ball x r)) →
      ∃ v : Set E,
        IsOpen v ∧ (v ∩ e₁).Nonempty ∧ (v ∩ e₂).Nonempty ∧
        ENNReal.ofReal tau * Metric.ediam v < mu (v \ (e₁ ∪ e₂))) :
    sigma * rho / 2 ≤ Metric.diam (localAttachmentComponent F chosen z rho) := by sorry
