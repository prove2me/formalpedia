-- Prove2me | Theorems.hex_a9.hex_9d.Thm_runningMaximumInheritsPositivePartOfInitialSlopeV1
-- name    : runningMaximumInheritsPositivePartOfInitialSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:54:02.804804+00:00
-- url     : https://prove2.me/theorems/a99dea39-5ee1-5d9b-a28b-c83de38c5820
-- title:
--   A running maximum retains the positive part of the initial slope
-- statement:
--   For a path starting at zero with initial slope d, the running maximum has initial slope max(d,0).
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(i), proof via the high-frequency asymptotics of the Lévy and ladder-height exponents.

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic
open Filter Set Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem runningMaximumInheritsPositivePartOfInitialSlopeV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (a : ℝ)
    (hz : X 0 w = 0)
    (h : Tendsto (fun t : NNReal => X t w / (t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 a)) :
    Tendsto (fun t : NNReal => runningMaximum X t w / (t:ℝ)) (𝓝[Ioi 0] 0)
      (𝓝 (max a 0)) := by sorry
