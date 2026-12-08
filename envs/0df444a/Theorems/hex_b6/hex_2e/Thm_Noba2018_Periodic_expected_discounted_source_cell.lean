-- Prove2me | Theorems.hex_b6.hex_2e.Thm_Noba2018_Periodic_expected_discounted_source_cell
-- name    : Noba2018.Periodic.expected_discounted_source_cell
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:21:53.07799+00:00
-- url     : https://prove2.me/theorems/b62e47fc-6896-53c7-b0a1-660b10ca7236
-- title:
--   Expected discounted source cell
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model


open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem weighted_stationary_increment_kernel
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (Z : Ω → E) (hZ : Measurable[𝓕 s] Z)
    (F : E × ℝ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ a, ‖F a‖ ≤ C) :
    (∫ ω, F (Z ω,L.X t ω-L.X s ω) ∂P) =
      ∫ ω, ∫ η, F (Z ω,L.X (t-s) η) ∂P ∂P := by
  letI : IsProbabilityMeasure P := L.isProbability
  let Y := fun ω => L.X t ω-L.X s ω
  let X := L.X (t-s)
  have hz : Measurable Z := hZ.mono (𝓕.le _) le_rfl
  have hy : Measurable Y := L.adapted.measurable.sub L.adapted.measurable
  have hx : Measurable X := L.adapted.measurable
  have hi : IndepFun Z Y P :=
    (indep_of_indep_of_le_right (L.indepIncrements s t hst)
      (measurable_iff_comap_le.1 hZ)).symm
  have hm : P.map Y = P.map X := (L.stationaryIncrements s t hst).map_eq
  have hj : P.map (fun ω => (Z ω,Y ω)) = (P.map Z).prod (P.map X) := by
    rw [hi.map_prod_eq_prod_map_map hz.aemeasurable hy.aemeasurable,hm]
  letI : IsProbabilityMeasure (P.map Z) := ⟨by rw [Measure.map_apply hz MeasurableSet.univ]; simp⟩
  letI : IsProbabilityMeasure (P.map X) := ⟨by rw [Measure.map_apply hx MeasurableSet.univ]; simp⟩
  have hI : Integrable F ((P.map Z).prod (P.map X)) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
  change (∫ ω, F (Z ω,Y ω) ∂P) = ∫ ω, ∫ η, F (Z ω,X η) ∂P ∂P
  rw [← integral_map (hz.prodMk hy).aemeasurable hF.aestronglyMeasurable, hj, integral_prod _ hI]
  have hG := hF.stronglyMeasurable.integral_prod_right' (ν := P.map X)
  rw [integral_map hz.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => integral_map hx.aemeasurable
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem finite_source_mesh_error_tendsto_zero
    (n : ℕ → ℕ) (A B W : ℕ → ℕ → ℝ) (H : ℝ)
    (hH : 0 ≤ H) (hWidth : ∀ m, (∑ i ∈ Finset.range (n m), W m i) ≤ H)
    (hLocal : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i < n m, ‖A m i-B m i‖ ≤ W m i*ε) :
    Tendsto (fun m => (∑ i ∈ Finset.range (n m), A m i) -
      (∑ i ∈ Finset.range (n m), B m i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(2*(H+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hLocal δ hd] with m hm
  rw [dist_zero_right,← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ Finset.range (n m), (A m i-B m i)‖ ≤
      ∑ i ∈ Finset.range (n m), ‖A m i-B m i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n m), W m i*δ :=
      Finset.sum_le_sum (fun i hi => hm i (Finset.mem_range.1 hi))
    _ = (∑ i ∈ Finset.range (n m), W m i)*δ := (Finset.sum_mul _ _ _).symm
    _ ≤ H*δ := mul_le_mul_of_nonneg_right (hWidth m) hd.le
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < 2*(H+1))).2
      nlinarith

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.expected_discounted_source_cell {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (q : ℝ)
    (Z : Ω → ℝ) (hZ : Measurable[𝓕 s] Z)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (w : ℝ → ℝ) (hw : Measurable w) (M : ℝ) (hM : ∀ x, ‖w x‖ ≤ M) :
    (∫ ω, if ω ∈ A then Real.exp (-q*(t : ℝ))*w (Z ω+(L.X t ω-L.X s ω)) -
        Real.exp (-q*(s : ℝ))*w (Z ω) else 0 ∂P) =
      ∫ ω, if ω ∈ A then
        Real.exp (-q*(t : ℝ))*(∫ η, w (Z ω+L.X (t-s) η) ∂P) -
        Real.exp (-q*(s : ℝ))*w (Z ω) else 0 ∂P := by sorry
