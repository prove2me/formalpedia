-- Prove2me | Theorems.hex_b1.hex_a9.Thm_RefractedLevy2010_Bridges_coupledNegativePoissonDriver
-- name    : RefractedLevy2010.Bridges.coupledNegativePoissonDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:53.718907+00:00
-- url     : https://prove2.me/theorems/b1a92574-1e5d-5691-bd4c-0b40efa091a3
-- title:
--   Coupled negative Poisson approximation has exact increment laws and no upward jumps
-- statement:
--   Coupled negative Poisson approximation has exact increment laws and no upward jumps.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.coupledNegativePoissonDriver {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (Y : ℝ≥0 → Ω' → ℝ)
    (v σ : ℝ) (hv : 0 < v) (hσ : 0≤σ)
    (hYc : ∀ᵐ ω ∂Q, IsCadlag (fun t => Y t ω))
    (hY : IdentDistrib (fun ω (t : ℝ≥0) => (N ω (v^2*(t:ℝ))-v^2*(t:ℝ))/v)
      (fun ω t => Y t ω) P Q) :
    ∃ Z : ℝ≥0 → Ω' → ℝ, IsLevyProcess Z Q ∧ (∀ t,Measurable (Z t)) ∧
      (∀ᵐ ω ∂Q,∀ t,Z t ω= -σ*Y t ω) ∧
      (∀ᵐ ω ∂Q, Antitone (fun t => Z t ω-σ*v*(t:ℝ))) ∧
      ∀ t θ, Integrable (fun ω => Real.exp (θ*Z t ω)) Q ∧
        (∫ ω,Real.exp (θ*Z t ω) ∂Q)
        = Real.exp ((t:ℝ)*(v^2*(Real.exp (-(σ/v)*θ)-1+(σ/v)*θ)))  := by sorry
