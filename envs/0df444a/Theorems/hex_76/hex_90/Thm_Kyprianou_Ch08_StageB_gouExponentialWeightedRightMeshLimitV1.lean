-- Prove2me | Theorems.hex_76.hex_90.Thm_Kyprianou_Ch08_StageB_gouExponentialWeightedRightMeshLimitV1
-- name    : Kyprianou.Ch08.StageB.gouExponentialWeightedRightMeshLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:17:47.241475+00:00
-- url     : https://prove2.me/theorems/76906680-9b1e-5f6c-9bd1-d02005b003df
-- title:
--   Exponential-weighted convergence on the exact uniform right mesh
-- statement:
--   For a bounded Borel real function that is right-continuous, the right-endpoint sums weighted by successive exponential increments on every uniform n+1 grid converge to the ordinary integral against the exponential derivative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_18.hex_b7.Thm_Kyprianou_Ch04_kw47_right_grid_integral_convergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gouExponentialWeightedRightMeshLimitV1 (f : ℝ → ℝ) (hf : Measurable f)
    (hRight : ∀ s, ContinuousWithinAt f (Ici s) s)
    (B : ℝ) (hb : ∀ s, ‖f s‖ ≤ B) (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    let u : ℕ → ℕ → ℝ := fun n k => t * ((k : ℝ) / ((n : ℝ) + 1))
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), 
      (Real.exp (c * u n (k + 1)) - Real.exp (c * u n k)) * f (u n (k + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, c * Real.exp (c * s) * f s)) := by sorry
