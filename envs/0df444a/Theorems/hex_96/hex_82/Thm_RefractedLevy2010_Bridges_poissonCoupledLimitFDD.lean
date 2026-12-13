-- Prove2me | Theorems.hex_96.hex_82.Thm_RefractedLevy2010_Bridges_poissonCoupledLimitFDD
-- name    : RefractedLevy2010.Bridges.poissonCoupledLimitFDD
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:00:02.885617+00:00
-- url     : https://prove2.me/theorems/9682f29e-baae-584f-91b6-ee8a09fb1654
-- title:
--   Identify the coupled Gaussian limit by its exact Brownian finite-dimensional laws
-- statement:
--   Identify the coupled Gaussian limit by its exact Brownian finite-dimensional laws.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory ProbabilityTheory Set Filter BellWilliams2001.ThresholdPolicy
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonCoupledLimitFDD {Ω Ω' Ω'' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    (P : Measure Ω) (Q : Measure Ω') (R : Measure Ω'')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q) (hBc : ∀ ω,Continuous (B · ω))
    (ι : ℕ → ℕ) (hι : StrictMono ι)
    (Y : ℕ → Ω'' → ℝ → Fin 1 → ℝ) (Ylim : Ω'' → ℝ → Fin 1 → ℝ)
    (hY : ∀ᶠ n in atTop, IdentDistrib (fun ω (t : ℝ≥0) => Y n ω t)
      (fun ω (t : ℝ≥0) (_ : Fin 1) =>
        (N ω (((ι n):ℝ)^2*t)-((ι n):ℝ)^2*t)/(ι n:ℝ)) R P)
    (hYm : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Y n ω t 0) R)
    (hZm : ∀ (t : ℝ≥0), AEMeasurable (fun ω => Ylim ω t 0) R)
    (hConv : ∀ᵐ ω ∂ R, ∀ t : ℝ, 0≤t →
      Tendsto (fun n => supDist (Y n ω) (Ylim ω) t) atTop (𝓝 0)) :
    IsPreBrownianReal (fun t ω => Ylim ω t 0) R  := by sorry
