-- Prove2me | Theorems.hex_69.hex_f3.Thm_Mata2024_Bridges_expectedDiscountedUpperEpisode
-- name    : Mata2024.Bridges.expectedDiscountedUpperEpisode
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:47:38.352903+00:00
-- url     : https://prove2.me/theorems/69f3e04d-fb8d-5048-bd84-f2355a39d965
-- title:
--   expectedDiscountedUpperEpisode
-- statement:
--   Apply the exact whole-path strong Markov property to the discounted payoff in a single upper episode.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.expectedDiscountedUpperEpisode {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0<q) (f : ℝ→ℝ) (hf : Measurable f)
    (Z : ℝ≥0→Ω→ℝ) (U D : Ω→WithTop ℝ≥0) (hU : IsStoppingTime F U)
    (hD : let δ (p : ℝ≥0→ℝ) :=
        firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, U ω=(s:WithTop ℝ≥0) →
        let p (u : ℝ≥0) := M.X (s+u) ω-M.X s ω
        D ω=(s:WithTop ℝ≥0)+δ p ∧
        ∀ u : ℝ≥0,(u:WithTop ℝ≥0)<δ p → Z (s+u) ω=a-(LevyExtrema.SBA.runSup p u-p u)) :
    let δ (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let g (p : ℝ≥0→ℝ) (u : ℝ≥0) := f (a-(LevyExtrema.SBA.runSup p u-p u))
    (∫ ω, ∫ t in Ici (0:ℝ),
        if U ω≤(t.toNNReal:WithTop ℝ≥0) ∧ (t.toNNReal:WithTop ℝ≥0)<D ω
        then Real.exp (-q*t)*f (Z t.toNNReal ω) else 0 ∂volume ∂P) =
      (∫ ω,disc q (U ω) ∂P) *
        (∫ ω,∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<δ (fun u => M.X u ω)
          then Real.exp (-q*t)*g (fun u => M.X u ω) t.toNNReal else 0 ∂volume ∂P) := by sorry
