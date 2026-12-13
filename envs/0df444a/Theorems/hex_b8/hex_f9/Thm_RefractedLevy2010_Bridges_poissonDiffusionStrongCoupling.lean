-- Prove2me | Theorems.hex_b8.hex_f9.Thm_RefractedLevy2010_Bridges_poissonDiffusionStrongCoupling
-- name    : RefractedLevy2010.Bridges.poissonDiffusionStrongCoupling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:36:07.157799+00:00
-- url     : https://prove2.me/theorems/b8f99bb8-9403-5999-938b-d829a9f2b9c6
-- title:
--   Actual centered Poisson paths and a Brownian-law process share a compact-uniform coupling
-- statement:
--   Actual centered Poisson paths and a Brownian-law process share a compact-uniform coupling.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter BellWilliams2001.ThresholdPolicy RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonDiffusionStrongCoupling {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q) :
    ∃ (ι : ℕ → ℕ), StrictMono ι ∧
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (R : Measure Ω₁),
      IsProbabilityMeasure R ∧ ∃ (Y : ℕ → ℝ≥0 → Ω₁ → ℝ) (G : ℝ≥0 → Ω₁ → ℝ),
      IsPreBrownianReal G R ∧
      (∀ n,IdentDistrib (fun ω t => Y n t ω)
        (fun ω (t : ℝ≥0) => (N ω (((ι n):ℝ)^2*t)-((ι n):ℝ)^2*t)/(ι n:ℝ)) R P) ∧
      (∀ n ω,IsCadlag (fun t => Y n t.toNNReal ω)) ∧
      (∀ᵐ ω ∂ R, ∀ K : ℝ≥0,∀ e>0,∀ᶠ n in atTop,
        ∀ t≤K,|Y n t ω-G t ω|<e)  := by sorry
