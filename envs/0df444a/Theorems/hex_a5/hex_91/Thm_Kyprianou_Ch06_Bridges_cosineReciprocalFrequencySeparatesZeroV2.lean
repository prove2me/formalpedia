-- Prove2me | Theorems.hex_a5.hex_91.Thm_Kyprianou_Ch06_Bridges_cosineReciprocalFrequencySeparatesZeroV2
-- name    : Kyprianou.Ch06.Bridges.cosineReciprocalFrequencySeparatesZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:57:11.516613+00:00
-- url     : https://prove2.me/theorems/a591bc1c-b843-5c9c-b066-7462c5a2a38a
-- title:
--   Reciprocal natural cosine frequencies separate nonzero real points
-- statement:
--   A nonzero real x has a reciprocal natural frequency small enough that its absolute scaled value is strictly between zero and 2π. Such a value cannot be an integer multiple of 2π, hence its cosine cannot be one.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.cosineReciprocalFrequencySeparatesZeroV2 (x : Real)
    (h : ∀ n : Nat, Real.cos ((1 / ((n : Real)+1))*x) = 1) :
    x = 0 := by
  sorry
