-- Prove2me | Theorems.hex_bd.hex_76.Thm_Noba2021_Bridges_finiteMeasureCumulativeStieltjes
-- name    : Noba2021.Bridges.finiteMeasureCumulativeStieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:16.585468+00:00
-- url     : https://prove2.me/theorems/bd768ff1-c76b-5681-8462-39c6fa424e6b
-- title:
--   A finite measure is the Stieltjes measure of its cumulative mass
-- statement:
--   Construct the right-continuous cumulative function, then verify equality on lower half-lines.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteMeasureCumulativeStieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ G : StieltjesFunction ℝ, (∀ t, G t=(μ (Iic t)).toReal) ∧ G.measure=μ := by sorry
