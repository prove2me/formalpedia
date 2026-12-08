-- Prove2me | Theorems.hex_91.hex_5d.Thm_Noba2018_Periodic_periodic_closed_localized_budget_of_real_ledger
-- name    : Noba2018.Periodic.periodic_closed_localized_budget_of_real_ledger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:25:59.959511+00:00
-- url     : https://prove2.me/theorems/915d4492-9282-5506-aaaf-44ec58c7f9db
-- title:
--   Periodic closed localized budget of real ledger
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_90.hex_cc.Thm_Noba2018_Periodic_closed_arrival_sum_integrable
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem ofReal_closed_arrival_sum_eq_tsum
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (θ : ℝ≥0) (F : ℕ → ℝ) (hF : ∀ i, T i ω ≤ θ → 0 ≤ F i) :
    ENNReal.ofReal (∑ i ∈ Finset.range (count T θ ω), F i) =
      ∑' i, if T i ω ≤ θ then ENNReal.ofReal (F i) else 0 := by
  have hc := (count_path_geometry T ω hmono htop).1
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hF i ((hc _ _).2 (Finset.mem_range.1 hi)))]
  rw [tsum_eq_sum (s := Finset.range (count T θ ω))]
  · exact Finset.sum_congr rfl fun i hi => (if_pos ((hc _ _).2 (Finset.mem_range.1 hi))).symm
  · intro i hi
    exact if_neg fun h => hi (Finset.mem_range.2 ((hc _ _).1 h))

private theorem expected_smooth_ledger_budget_ennreal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (C E V D J B : Ω → ℝ) (g₀ : ℝ)
    (hC : Integrable C P) (hE : Integrable E P) (hJ : Integrable J P) (hB : Integrable B P)
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ C ω+E ω)
    (hterminal : ∀ᵐ ω ∂P, V ω ≤ E ω)
    (hpaid : ∀ᵐ ω ∂P, C ω+J ω ≤ B ω)
    (hLedger : (∫ ω, E ω ∂P) = g₀ + (∫ ω, D ω ∂P) + (∫ ω, J ω ∂P))
    (hHJB : (∫ ω, D ω ∂P) + (∫ ω, B ω ∂P) ≤ 0) :
    (∫⁻ ω, ENNReal.ofReal (C ω+V ω) ∂P) ≤ ENNReal.ofReal g₀ := by
  have hp := integral_mono_ae (hC.add hJ) hB hpaid
  change (∫ ω, C ω+J ω ∂P) ≤ (∫ ω, B ω ∂P) at hp
  rw [integral_add hC hJ] at hp
  have hmono : (∫⁻ ω, ENNReal.ofReal (C ω+V ω) ∂P) ≤
      (∫⁻ ω, ENNReal.ofReal (C ω+E ω) ∂P) := by
    apply lintegral_mono_ae
    filter_upwards [hterminal] with ω hω
    exact ENNReal.ofReal_le_ofReal (add_le_add_right hω _)
  apply hmono.trans
  · have H := ofReal_integral_eq_lintegral_ofReal (hC.add hE) hnonneg
    change ENNReal.ofReal (∫ ω, C ω+E ω ∂P) = (∫⁻ ω, ENNReal.ofReal (C ω+E ω) ∂P) at H
    rw [← H]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_add hC hE]
    linarith

private theorem closed_local_cash_add_paid_correction_le_positive_gain
    (N : ℕ) (Q A C : ℕ → ℝ) (gate : ℕ → Prop)
    (g : ℝ → ℝ) (R : ℝ)
    (_hq : ∀ i, 0 ≤ Q i)
    (hFunded : ∀ i < N, gate i → 0 ≤ A i ∧ A i ≤ R ∧ 0 ≤ C i ∧ C i ≤ A i) :
    let w := fun x => g (min x (R+1))
    (∑ i ∈ Finset.range N, if gate i then Q i*C i else 0) +
      (∑ i ∈ Finset.range N, if gate i then Q i*(w (A i-C i)-w (A i)) else 0) ≤
      ∑ i ∈ Finset.range N, if gate i then max 0 (Q i*(C i+g (A i-C i)-g (A i))) else 0 := by
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : gate i
  · have H := hFunded i (Finset.mem_range.1 hi) h
    have h₁ : min (A i) (R+1) = A i := min_eq_left (by linarith [H.2.1])
    have h₂ : min (A i-C i) (R+1) = A i-C i := min_eq_left (by linarith [H.2.1,H.2.2.1])
    rw [if_pos h,if_pos h,if_pos h,h₁,h₂]
    calc
      _ = Q i*(C i+g (A i-C i)-g (A i)) := by ring
      _ ≤ _ := le_max_right _ _
  · simp [h]

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.periodic_closed_localized_budget_of_real_ledger {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q R : ℝ) (hq : 0 ≤ q) (hR : 0 ≤ R)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a F : ℕ → Ω → ℝ) (ha : ∀ i, Measurable (a i)) (hF : ∀ i, Measurable (F i))
    (θ : Ω → ℝ≥0) (hθ : Measurable θ) (H : ℝ≥0) (hθH : ∀ ω, θ ω ≤ H)
    (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ)
    (hM : ∀ z, ‖g (min z (R+1))‖ ≤ M)
    (hFunded : ∀ᵐ ω ∂P, ∀ i, T i ω ≤ θ ω →
      0 ≤ F i ω ∧ F i ω ≤ R ∧ 0 ≤ a i ω ∧ a i ω ≤ F i ω)
    (E V : Ω → ℝ) (hE : Integrable E P) (hE0 : ∀ᵐ ω ∂P, 0 ≤ E ω)
    (hV : ∀ᵐ ω ∂P, V ω ≤ E ω) (hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω) (d : ℝ) :
    let w := fun z => g (min z (R+1))
    let Q := fun n ω => Real.exp (-q*(T n ω : ℝ))
    let C := fun ω => ∑ n ∈ Finset.range (count T (θ ω) ω), Q n ω*a n ω
    let J := fun ω => ∑ n ∈ Finset.range (count T (θ ω) ω),
      Q n ω*(w (F n ω-a n ω)-w (F n ω))
    let B := fun ω => ∑ n ∈ Finset.range (count T (θ ω) ω),
      max 0 (Q n ω*(a n ω+g (F n ω-a n ω)-g (F n ω)))
    (Integrable B P → d+(∫ ω, B ω ∂P) ≤ 0) →
    ((∫ ω, E ω ∂P) = w x+d+(∫ ω, J ω ∂P)) →
    (∫⁻ ω, (∑' n, if T n ω ≤ θ ω then ENNReal.ofReal (Q n ω*a n ω) else 0) +
      ENNReal.ofReal (V ω) ∂P) ≤ ENNReal.ofReal (w x) := by sorry
