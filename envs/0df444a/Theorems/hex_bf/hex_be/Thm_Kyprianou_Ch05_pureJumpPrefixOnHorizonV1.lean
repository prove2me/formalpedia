-- Prove2me | Theorems.hex_bf.hex_be.Thm_Kyprianou_Ch05_pureJumpPrefixOnHorizonV1
-- name    : Kyprianou.Ch05.pureJumpPrefixOnHorizonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:54:53.151339+00:00
-- url     : https://prove2.me/theorems/bfbee41c-27c6-4d6b-8d6c-b9acb264dab9
-- title:
--   Represent a pure-jump path on a finite horizon by a single summable prefix family
-- statement:
--   Use the jumps on (0,T], extended by zero, as one absolutely summable family. For t ≤ T the original restricted jump sum equals its prefix.
-- source:
--   Kyprianou (2006), Exercise 5.9; deterministic variation clock lemmas.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.pureJumpPrefixOnHorizonV1
    (f : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hf : ∀ t : ℝ≥0,
      Summable (fun s : Ioc (0 : ℝ≥0) t => |f s - leftLim f s|) ∧
      f t = ∑' s : Ioc (0 : ℝ≥0) t, (f s - leftLim f s)) :
    ∃ j : ℝ≥0 → ℝ, Summable (fun s => |j s|) ∧
      ∀ t ∈ Icc 0 T, f t = ∑' s, if s ≤ t then j s else 0 := by sorry
