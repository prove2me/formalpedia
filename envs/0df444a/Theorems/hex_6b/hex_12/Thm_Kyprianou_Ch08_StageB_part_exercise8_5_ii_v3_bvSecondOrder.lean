-- Prove2me | Theorems.hex_6b.hex_12.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_bvSecondOrder
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_bvSecondOrder
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T11:21:09.768255+00:00
-- url     : https://prove2.me/theorems/6b12c615-bc20-59fb-bbcb-421036fa5b04
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: BV second-order remainder (finite mass)
-- statement:
--   If nu(-infty,0) < infty then the integral of (e^{beta y} - 1) over (-infty,0) tends to -nu(-infty,0) as beta tends to infinity, by dominated convergence with dominator 1.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii).

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_bvSecondOrder :
    ∀ (ν : Measure ℝ),
  ν (Set.Iio (0 : ℝ)) < ⊤ →
  Tendsto
    (fun β : ℝ => ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
    atTop (𝓝 (-(ν (Set.Iio (0 : ℝ))).toReal)) := by
  sorry

end Kyprianou.Ch08.StageB
