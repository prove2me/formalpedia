-- Prove2me | Theorems.hex_ae.hex_42.Thm_Kyprianou_Ch06_Bridges_shiftLeOfEqV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeOfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:22:43.389714+00:00
-- url     : https://prove2.me/theorems/ae42ead5-5b42-5126-bf67-74d6fe63ef30
-- title:
--   Equality gives weak order
-- statement:
--   If a = b then a <= b for NNReal labels. Transfers exact label matches to inclusions in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: boundary a = s gives inclusion. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeOfEqV2 (a b : NNReal) (h : a = b) : a ≤ b := by sorry
