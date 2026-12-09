-- Prove2me | Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
-- name    : Noba2021.Bridges.atomStieltjesBridge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:13:02.502838+00:00
-- url     : https://prove2.me/theorems/ba48f8b4-507a-5b05-b9f3-c1d9c90e24b9
-- title:
--   Benchmark Stieltjes measure retains the initial atom
-- statement:
--   A right-continuous Stieltjes regulator vanishing strictly before zero has precisely the benchmark path measure when restricted to nonnegative time.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.atomStieltjesBridge (A : StieltjesFunction ℝ) (hA : ∀ t < 0, A t = 0) :
    pathMeasure (fun t : ℝ≥0 => A (t : ℝ)) = A.measure ∧ A.measure (Iio 0) = 0 := by sorry
