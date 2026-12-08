-- Prove2me | Theorems.hex_90.hex_cc.Thm_Noba2018_Periodic_closed_arrival_sum_integrable
-- name    : Noba2018.Periodic.closed_arrival_sum_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:32.484803+00:00
-- url     : https://prove2.me/theorems/90cc2a96-d4b4-57d8-8a65-19b21fa155e7
-- title:
--   Closed arrival sum integrable
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fa.hex_07.Thm_Noba2018_Periodic_expected_periodic_paid_mesh_closed_stop_tendsto
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem closed_arrival_sum_eq_horizon_gate
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (θ H : ℝ≥0) (hθ : θ ≤ H) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.range (count T θ ω), F i) =
      ∑ i ∈ Finset.range (count T H ω), if T i ω ≤ θ then F i else 0 := by
  have hc := (count_path_geometry T ω hmono htop).1
  have hN : count T θ ω ≤ count T H ω := by
    by_contra! h
    exact Nat.lt_irrefl _ ((hc _ H).1 (((hc _ θ).2 h).trans hθ))
  calc
    _ = ∑ i ∈ Finset.range (count T θ ω), if T i ω ≤ θ then F i else 0 :=
      Finset.sum_congr rfl fun i hi => (if_pos ((hc i θ).2 (Finset.mem_range.1 hi))).symm
    _ = _ := Finset.sum_subset (Finset.range_subset_range.2 hN) (fun i _ h =>
      if_neg (fun hi => h (Finset.mem_range.2 ((hc i θ).1 hi))))

private theorem measurable_finite_arrival_sum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (F : ℕ → Ω → ℝ) (hF : ∀ i, Measurable (F i)) :
    Measurable (fun ω => ∑ i ∈ Finset.range (count T H ω), F i ω) := by
  have hm : Measurable (count T H) := (hT.2.2.2.2.1 H).mono (𝓕.le H) le_rfl
  have he (ω : Ω) : (∑ i ∈ Finset.range (count T H ω), F i ω) =
      ∑' i, if i < count T H ω then F i ω else 0 := by
    rw [tsum_eq_sum (s := Finset.range (count T H ω))]
    · exact Finset.sum_congr rfl fun i hi => (if_pos (Finset.mem_range.1 hi)).symm
    · exact fun i hi => if_neg (mt Finset.mem_range.2 hi)
  have H : (fun ω => ∑ i ∈ Finset.range (count T H ω), F i ω) =
      (fun ω => ∑' i, if i < count T H ω then F i ω else 0) := funext he
  rw [H]
  apply Measurable.tsum
  intro i
  exact (hF i).ite (measurableSet_lt measurable_const hm) measurable_const

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.closed_arrival_sum_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (θ : Ω → ℝ≥0) (hθ : Measurable θ) (H : ℝ≥0) (hθH : ∀ ω, θ ω ≤ H)
    (F : ℕ → Ω → ℝ) (hF : ∀ i, Measurable (F i))
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ᵐ ω ∂P, ∀ i, T i ω ≤ θ ω → ‖F i ω‖ ≤ M) :
    Integrable (fun ω => ∑ i ∈ Finset.range (count T (θ ω) ω), F i ω) P := by sorry
