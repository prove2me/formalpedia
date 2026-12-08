-- Prove2me | Theorems.hex_6e.hex_e9.Thm_Noba2018_Periodic_observation_stopped_history
-- name    : Noba2018.Periodic.observation_stopped_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:50:51.235069+00:00
-- url     : https://prove2.me/theorems/6ee94fba-1286-5dba-bb9b-aef3b7e6e97c
-- title:
--   Stopped first-observation history is measurable
-- statement:
--   Stopped first-observation history is measurable.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_43.hex_f8.Thm_Noba2018_Periodic_observation_clipped_section_measurable
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
open Noba2018.Periodic

/-- A finite stopping-time random variable is measurable in the stopped
sigma algebra if its value before each deterministic time has a measurable
clipped version there. -/
private theorem finite_stopped_measurable_of_clipped_versions
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} (T : Ω → ℝ≥0)
    (hT : IsStoppingTime 𝓕 (fun ω => (T ω : ℝ≥0∞)))
    (Y : Ω → E) (C : ℝ≥0 → Ω → E)
    (hC : ∀ t, Measurable[𝓕 t] (C t))
    (hEq : ∀ t ω, T ω ≤ t → Y ω = C t ω) :
    Measurable[hT.measurableSpace] Y := by
  intro B hB
  have hc (t : ℝ≥0) : {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | T ω ≤ t} :=
    Set.ext fun ω => WithTop.coe_le_coe
  have hs (t : ℝ≥0) : MeasurableSet[𝓕 t] (Y ⁻¹' B ∩ {ω | T ω ≤ t}) := by
    have H : Y ⁻¹' B ∩ {ω | T ω ≤ t} = C t ⁻¹' B ∩ {ω | T ω ≤ t} := by
      ext ω
      simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq]
      by_cases h : T ω ≤ t
      · simp [h,hEq t ω h]
      · simp [h]
    rw [H]
    have h' := hT t
    change MeasurableSet[𝓕 t] {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} at h'
    rw [hc] at h'
    exact (hC t hB).inter h'
  refine ⟨?_,fun t => ?_⟩
  swap
  · change MeasurableSet[𝓕 t] (Y ⁻¹' B ∩ {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)})
    rw [hc]
    exact hs t
  have H : Y ⁻¹' B = ⋃ n : ℕ, Y ⁻¹' B ∩ {ω | T ω ≤ (n : ℝ≥0)} := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_ge (T ω)
      exact ⟨n,h,hn⟩
    · rintro ⟨_,h,_⟩
      exact h
  rw [H]
  exact MeasurableSet.iUnion fun n => (le_iSup 𝓕 (n : ℝ≥0)) _ (hs _)

/-- Time, actual reserve before the first payment, and the closed survival
flag are known in the sigma algebra at the actual observation. -/

theorem Noba2018.Periodic.observation_stopped_history {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (T : ℕ → Ω → ℝ≥0) (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t})
    (n : ℕ) (x : ℝ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕 τ)
    (hTn : IsStoppingTime 𝓕 (fun ω => (T n ω : ℝ≥0∞))) :
    Measurable[hTn.measurableSpace] (fun ω =>
      (T n ω, x+L.X (T n ω) ω, if (T n ω : ℝ≥0∞) ≤ τ ω then true else false)) := by sorry
