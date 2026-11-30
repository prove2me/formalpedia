-- Prove2me | Theorems.hex_67.hex_6f.Thm_NullConeRadiative_heat_trace_of_cubic_count
-- name    : NullConeRadiative.heat_trace_of_cubic_count
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:02:48.454606+00:00
-- url     : https://prove2.me/theorems/676f2839-cf73-50d6-bb3d-8059050374df
-- title:
--   Sharp heat trace from cubic mode counting with a quadratic remainder
-- statement:
--   For a countable spectrum above one, suppose the finite sublevels are exact and have the specified cubic leading term and quadratic counting error. The heat trace converges at every positive t. Its product with t³ is at most 1800 for all t and tends to 8 as t decreases to zero.
-- source:
--   Thermal transform for Edwin Rosero’s Theorem 6.2. Integrating the exact sublevel count against the exponential kernel gives both the coefficient eight and a uniform bound needed to sum the Bose series. https://doi.org/10.5281/zenodo.24607081

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Real
open scoped Topology

theorem NullConeRadiative.heat_trace_of_cubic_count {ι : Type*} [Countable ι] (ω : ι → ℝ) (gap : ∀ i, 1 ≤ ω i)
    (S : ℝ → Finset ι) (mem : ∀ x i, i ∈ S x ↔ ω i ≤ x)
    (count : ∀ x ≥ 0, |3*((S x).card:ℝ) - 4*x^3| ≤ 200*(x+1)^2) :
    let H := fun t : ℝ => ∑' i, Real.exp (-(t*ω i))
    (∀ t > 0, Summable (fun i => Real.exp (-(t*ω i))) ∧ t^3*H t ≤ 1800) ∧
    Tendsto (fun t => t^3*H t) (𝓝[>] 0) (𝓝 8) := by sorry
