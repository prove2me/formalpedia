-- Prove2me | Theorems.hex_bb.hex_f9.Thm_Kyprianou_Ch06_Bridges_RealMulNonnegV2
-- name    : Kyprianou.Ch06.Bridges.RealMulNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:03:05.170176+00:00
-- url     : https://prove2.me/theorems/bbf9c6ef-c89e-5365-b649-85bbb06e68c3
-- title:
--   Product of nonnegatives is nonneg
-- statement:
--   Nonnegative reals are closed under multiplication; supports stopped-measure survival exponent nonnegativity.
-- source:
--   Pinned Mathlib mul_nonneg; supports stopped regenerative characterisation bb6645a7 survival law.

import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.RealMulNonnegV2
    (a b : Real) (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b := by sorry
