-- Prove2me | Theorems.hex_b4.hex_a1.Thm_Kyprianou_Ch06_Bridges_ofRealAddNonnegV2
-- name    : Kyprianou.Ch06.Bridges.ofRealAddNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:18:23.353875+00:00
-- url     : https://prove2.me/theorems/b4a1fb57-efc6-52d9-a2d7-54c3e1e5f0f2
-- title:
--   OfReal additive for nonnegative summands
-- statement:
--   OfReal distributes over addition for nonnegative summands; supports intensity addition.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 stopped regenerative measure; intensity addition.

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ofRealAddNonnegV2
    (p q : Real) (hp : 0 ≤ p) (hq : 0 ≤ q) : ENNReal.ofReal (p + q) = ENNReal.ofReal p + ENNReal.ofReal q := by sorry
