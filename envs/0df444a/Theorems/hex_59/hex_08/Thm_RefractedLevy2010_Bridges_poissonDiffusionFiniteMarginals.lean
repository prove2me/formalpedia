-- Prove2me | Theorems.hex_59.hex_08.Thm_RefractedLevy2010_Bridges_poissonDiffusionFiniteMarginals
-- name    : RefractedLevy2010.Bridges.poissonDiffusionFiniteMarginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:41:57.793248+00:00
-- url     : https://prove2.me/theorems/590889c5-6386-57a2-ad0e-e86c2634d59a
-- title:
--   Diffusion-scaled true Poisson finite marginals converge to Brownian marginals
-- statement:
--   Diffusion-scaled true Poisson finite marginals converge to Brownian marginals.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonDiffusionFiniteMarginals {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (I : Finset ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) ω (i : I) => (N ω ((n:ℝ)^2*(i:ℝ≥0))-(n:ℝ)^2*(i:ℝ≥0))/(n:ℝ))
      atTop (fun ω (i : I) => B i ω) (fun _ => P) Q  := by sorry
