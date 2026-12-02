-- Prove2me | Theorems.hex_9d.hex_23.Thm_Kyprianou_Ch06_Bridges_RealNegNonposV2
-- name    : Kyprianou.Ch06.Bridges.RealNegNonposV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:09:17.705849+00:00
-- url     : https://prove2.me/theorems/9d23dea6-37af-564a-a1c6-f322a3e47b8e
-- title:
--   Negation of nonneg is nonpos
-- statement:
--   Negating a nonneg real is nonpos; supports survival exponent sign in stopped-measure characterisation.
-- source:
--   Pinned Mathlib neg_nonpos; supports bb6645a7 survival exponent negativity.

import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.RealNegNonposV2
    (x : Real) (hx : 0 <= x) : -x <= 0 := by sorry
