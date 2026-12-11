-- Prove2me | Theorems.hex_bc.hex_fd.Thm_StableMatchingBounds_geometricBenchmarkC0_eq_tsum_log_one_add_inv
-- name    : StableMatchingBounds.geometricBenchmarkC0_eq_tsum_log_one_add_inv
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:29:15.667536+00:00
-- url     : https://prove2.me/theorems/bcfdf9e8-438f-56f5-aea8-aacb6558376b
-- title:
--   Series for the geometric benchmark $C_0$
-- statement:
--   The geometric reveal benchmark has the convergent log series
--
--   $$
--   C_0=\sum_{k\ge0}\frac{2\log(1+1/(k+1))}{k+3}.
--   $$
--
--   This is the representation used for the numerical enclosures.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/GeometricBenchmark.lean#L170-L174
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation

open Filter Topology Asymptotics

open StableMatchingBounds

theorem StableMatchingBounds.geometricBenchmarkC0_eq_tsum_log_one_add_inv :
    geometricBenchmarkC0 =
      ∑' k : ℕ, 2 * Real.log (1 + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 3) := by sorry
