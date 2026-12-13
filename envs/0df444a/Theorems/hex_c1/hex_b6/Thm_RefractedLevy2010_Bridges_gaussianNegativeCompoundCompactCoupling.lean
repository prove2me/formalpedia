-- Prove2me | Theorems.hex_c1.hex_b6.Thm_RefractedLevy2010_Bridges_gaussianNegativeCompoundCompactCoupling
-- name    : RefractedLevy2010.Bridges.gaussianNegativeCompoundCompactCoupling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:54.182925+00:00
-- url     : https://prove2.me/theorems/c1b6bad2-9011-50a0-9ceb-bc7bdb14cf55
-- title:
--   True negative compensated Poisson diffusions converge compact-uniformly on one space
-- statement:
--   True negative compensated Poisson diffusions converge compact-uniformly on one space.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.gaussianNegativeCompoundCompactCoupling (σ : ℝ) (hσ : 0≤σ) :
    ∃ (v : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ StrictMono v ∧ (∀ n,σ<(v n:ℝ)) ∧
      ∃ (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ),
        (∀ n,IsLevyProcess (F n) P) ∧ (∀ n t,Measurable (F n t)) ∧
        (∀ t,Measurable (G t)) ∧ G 0=(fun _ => 0) ∧
        (∀ᵐ ω ∂P,∀ n,Antitone (fun t => F n t ω-σ*(v n:ℝ)*(t:ℝ))) ∧
        (∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t=>F n t ω) (fun t=>G t ω) atTop (Iic T)) ∧
        ∀ n t θ, Integrable (fun ω => Real.exp (θ*F n t ω)) P ∧
          (∫ ω,Real.exp (θ*F n t ω) ∂P)
          = Real.exp ((t:ℝ)*((v n:ℝ)^2*(Real.exp (-(σ/(v n:ℝ))*θ)-1+(σ/(v n:ℝ))*θ)))  := by sorry
