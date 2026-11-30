-- Prove2me | Theorems.hex_bf.hex_76.Thm_Kyprianou_Ch05_WorkerF_conditionalCreepingRatio
-- name    : Kyprianou.Ch05.WorkerF.conditionalCreepingRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:33.76982+00:00
-- url     : https://prove2.me/theorems/bf7679f5-aa9a-4afd-8d5c-a5d48a547759
-- title:
--   conditionalCreepingRatio
-- statement:
--   Normalise the creeping ratio by the killed crossing probability.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.conditionalCreepingRatio
    (p H C : ℝ → ℝ) (d a η : ℝ) (hη : 0 < η)
    (hC : ∀ᶠ x in atTop, C x = η*H x)
    (hp : Tendsto (fun x => p x/H x) atTop (nhds (d*a))) :
    Tendsto (fun x => p x/C x) atTop (nhds (d*a/η))  := by
  sorry
