-- Prove2me | Theorems.hex_55.hex_cb.Thm_RefractedLevy2010_Bridges_poissonScaledCTightCoupling
-- name    : RefractedLevy2010.Bridges.poissonScaledCTightCoupling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:51:16.907272+00:00
-- url     : https://prove2.me/theorems/55cbd855-2d70-55cd-8f8d-a0af5cb2f7a9
-- title:
--   True centered Poisson paths admit a compact-uniform continuous subsequential coupling
-- statement:
--   True centered Poisson paths admit a compact-uniform continuous subsequential coupling.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy
open scoped Topology NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.poissonScaledCTightCoupling {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) :
    let Z (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      (N ω ((n:ℝ)^2*t)-(n:ℝ)^2*t)/(n:ℝ)
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (R : Measure Ω'')
      (Zlim : Ω'' → ℝ → Fin 1 → ℝ), IsProbabilityMeasure R ∧
      (∀ ω (i : Fin 1), ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0)) ∧
      BellWilliams2001.ThresholdPolicy.CouplingConverges P R (fun k => Z (ψ k)) Zlim  := by sorry
