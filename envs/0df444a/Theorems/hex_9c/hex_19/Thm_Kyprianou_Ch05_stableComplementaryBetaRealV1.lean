-- Prove2me | Theorems.hex_9c.hex_19.Thm_Kyprianou_Ch05_stableComplementaryBetaRealV1
-- name    : Kyprianou.Ch05.stableComplementaryBetaRealV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:00.552983+00:00
-- url     : https://prove2.me/theorems/9c193424-1050-4fee-aa0b-25a9d1e5a214
-- title:
--   Real complementary beta integral
-- statement:
--   Real complementary beta integral
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stableComplementaryBetaRealV1 (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    (∫ r in (0 : Real)..1, r ^ (-alpha) * (1-r) ^ (alpha-1)) =
      Real.Gamma (1-alpha) * Real.Gamma alpha := by sorry
