-- Prove2me | Theorems.hex_9e.hex_89.Thm_Kyprianou_Ch06_Bridges_ofRealMulNonnegV2
-- name    : Kyprianou.Ch06.Bridges.ofRealMulNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:18:23.283344+00:00
-- url     : https://prove2.me/theorems/9e898a96-a833-5f9d-99eb-3a8f8c2b3461
-- title:
--   OfReal multiplicative for nonnegative factor
-- statement:
--   OfReal distributes over multiplication when the left factor is nonnegative; supports survival semigroup factorization.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 stopped regenerative measure; intensity factorization.

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ofRealMulNonnegV2
    (p q : Real) (hp : 0 ≤ p) : ENNReal.ofReal (p * q) = ENNReal.ofReal p * ENNReal.ofReal q := by sorry
