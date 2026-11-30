-- Prove2me | Theorems.hex_c7.hex_bf.Thm_Kyprianou_Ch05_creepingQuadraticGapV1
-- name    : Kyprianou.Ch05.creepingQuadraticGapV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:21.568629+00:00
-- url     : https://prove2.me/theorems/c7bf97d1-2df3-4b31-9f60-16b317a404bf
-- title:
--   creepingQuadraticGapV1
-- statement:
--   Split on the order of the two probabilities and multiply the appropriate inequality by a nonnegative factor.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingQuadraticGapV1 (a b c : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hc₁ : c ≤ a * b + 1 - a) (hc₂ : c ≤ a * b + 1 - b) :
    a * (1 - a) ≤ 1 - c := by sorry
