-- Prove2me | Theorems.hex_6a.hex_af.Thm_Kyprianou_Ch09_B1_sourceRussianGameCutoffExpectationV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameCutoffExpectationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:24:08.136617+00:00
-- url     : https://prove2.me/theorems/6aaf32b6-8612-52da-86a4-61b3d4c650c3
-- title:
--   Limit of cutoff expectations at extended stops
-- statement:
--   Use dominated convergence on the stopped rewards, keeping the terminal convention on non-stopping paths.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology

/-- A uniformly dominated, vanishing finite-time state reward can be
sampled at unbounded extended stops by deterministic cutoffs. Unlike
ordinary optional sampling this uses only terminal behaviour. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameCutoffExpectationV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0)
    (D : Ω → ℝ) (hD : Integrable D P)
    (hBound : ∀ᵐ w ∂P, (∀ t, ‖G t w‖ ≤ D w) ∧
      Tendsto (fun t => G t w) atTop (𝓝 0)) :
    let Ginf := fun w => match ρ w with
      | ⊤ => 0
      | (t : ℝ≥0) => G t w
    let Gn := fun (n : ℕ) w => G ((min (ρ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w
    (∀ n, AEStronglyMeasurable (Gn n) P) →
    Integrable Ginf P ∧
      Tendsto (fun n => ∫ w, Gn n w ∂P) atTop (𝓝 (∫ w, Ginf w ∂P)) := by sorry
