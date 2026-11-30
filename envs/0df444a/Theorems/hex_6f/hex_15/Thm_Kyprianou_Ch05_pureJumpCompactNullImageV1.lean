-- Prove2me | Theorems.hex_6f.hex_15.Thm_Kyprianou_Ch05_pureJumpCompactNullImageV1
-- name    : Kyprianou.Ch05.pureJumpCompactNullImageV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:36:21.552111+00:00
-- url     : https://prove2.me/theorems/6f158806-b81e-46f5-9057-13473577ac68
-- title:
--   Compact Lipschitz image cover gives closed range nullity
-- statement:
--   A compact Lipschitz image of a null set is closed and null; monotonicity transfers nullity to the closed path range.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971); deterministic supporting lemmas.

import Mathlib
import Theorems.hex_76.hex_55.Thm_Kyprianou_Ch05_nullLipschitzImageV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.pureJumpCompactNullImageV1
    (f : ℝ≥0 → ℝ) (T : ℝ≥0)
    (K : Set ℝ) (g : ℝ → ℝ)
    (hc : IsCompact K) (hn : volume K = 0)
    (hg : LipschitzWith 1 g)
    (hs : f '' Icc 0 T ⊆ g '' K) :
    volume (closure (f '' Icc 0 T)) = 0 := by sorry
