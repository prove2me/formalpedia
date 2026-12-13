-- Prove2me | Theorems.hex_92.hex_7b.Thm_RefractedLevy2010_Bridges_finiteNegativePRMProcess
-- name    : RefractedLevy2010.Bridges.finiteNegativePRMProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:21:11.512426+00:00
-- url     : https://prove2.me/theorems/927ba25f-b673-5fb9-aac7-5ad54b6b2e99
-- title:
--   A finite negative PRM strip yields a genuine Lévy process and exact moments
-- statement:
--   A finite negative PRM strip yields a genuine Lévy process and exact moments.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal NNReal Topology Function
noncomputable section
set_option maxHeartbeats 800000

theorem RefractedLevy2010.Bridges.finiteNegativePRMProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (B : Set ℝ) (hB : MeasurableSet B) (hBn : B⊆Iic 0) (hBf : ν B<⊤) :
    let N := poissonRandomMeasure K J
    let W (s t : ℝ) (ω : Ω) := -(∫⁻ z in Ioc s t ×ˢ B,ENNReal.ofReal (-z.2) ∂N ω).toReal
    let X (t : ℝ≥0) (ω : Ω) := W 0 t ω
    IsLevyProcess X P ∧ (∀ t,Measurable (X t)) ∧
      (∀ᵐ ω ∂P,Monotone (fun t : ℝ≥0 => -X t ω)) ∧
      ∀ t θ,0≤θ → (∫ ω,Real.exp (θ*X t ω) ∂P) =
        Real.exp ((t:ℝ)*(∫ y in B,Real.exp (θ*y)-1 ∂ν))  := by sorry
