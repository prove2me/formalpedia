-- Prove2me | Theorems.hex_ae.hex_00.Thm_RefractedLevy2010_Bridges_negativePoissonDiffusionLaw
-- name    : RefractedLevy2010.Bridges.negativePoissonDiffusionLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:21:10.308559+00:00
-- url     : https://prove2.me/theorems/ae0032a7-9110-55f1-b060-0618a86cd494
-- title:
--   The compensated negative Poisson diffusion approximation is a genuine Lévy process with exact moments
-- statement:
--   The compensated negative Poisson diffusion approximation is a genuine Lévy process with exact moments.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.negativePoissonDiffusionLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (v σ : ℝ) (hv : 0 < v) :
    let X (t : ℝ≥0) (ω : Ω) := (σ*v)*(t:ℝ)-(σ/v)*N ω (v^2*(t:ℝ))
    IsLevyProcess X P ∧ (∀ t, Measurable (X t)) ∧
    ∀ t θ, Integrable (fun ω => Real.exp (θ*X t ω)) P ∧
      (∫ ω,Real.exp (θ*X t ω) ∂P)
      = Real.exp ((t:ℝ)*(v^2*(Real.exp (-(σ/v)*θ)-1+(σ/v)*θ)))  := by sorry
