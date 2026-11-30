-- Prove2me | Theorems.hex_9c.hex_07.Thm_Kyprianou_Ch05_stableComplementaryBetaENNRealV1
-- name    : Kyprianou.Ch05.stableComplementaryBetaENNRealV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:04:14.149475+00:00
-- url     : https://prove2.me/theorems/9c07984b-4a4d-4f24-91a3-2e202b8bb7ae
-- title:
--   Nonnegative complementary beta integral normalisation
-- statement:
--   Nonnegative complementary beta integral normalisation
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stableComplementaryBetaENNRealV1 (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    (∫⁻ r in Ioo (0 : Real) 1,
      ENNReal.ofReal (r ^ (-alpha) * (1-r) ^ (alpha-1)) ∂volume) =
        ENNReal.ofReal (Real.Gamma (1-alpha) * Real.Gamma alpha) := by sorry
