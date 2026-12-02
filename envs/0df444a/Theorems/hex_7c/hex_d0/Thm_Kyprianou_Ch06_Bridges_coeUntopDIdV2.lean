-- Prove2me | Theorems.hex_7c.hex_d0.Thm_Kyprianou_Ch06_Bridges_coeUntopDIdV2
-- name    : Kyprianou.Ch06.Bridges.coeUntopDIdV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:00:17.557157+00:00
-- url     : https://prove2.me/theorems/7cd0d472-a4b1-5030-9db9-506cef791d2c
-- title:
--   Coe untopD identity for NNReal
-- statement:
--   UntopD of a coerced NNReal returns the original value; supports tail lifetime arithmetic.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 strict-tail regeneration; tail life untopD identity.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.coeUntopDIdV2
    (a : NNReal) : (WithTop.untopD 0 (a : WithTop NNReal) = a) := by sorry
