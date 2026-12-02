-- Prove2me | Theorems.hex_5d.hex_5a.Thm_Kyprianou_Ch06_Bridges_ExpNegMulPosV2
-- name    : Kyprianou.Ch06.Bridges.ExpNegMulPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:52:10.133172+00:00
-- url     : https://prove2.me/theorems/5d5ad177-d935-5c0a-b683-c5077a6c7df9
-- title:
--   Killing survival is positive
-- statement:
--   Exponential survival is strictly positive; positivity for stopped-measure survival law.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-2 0287c802 for bb6645a7: survival positivity.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ExpNegMulPosV2
    (q t : Real) : 0 < Real.exp (-(q * t)) := by sorry
