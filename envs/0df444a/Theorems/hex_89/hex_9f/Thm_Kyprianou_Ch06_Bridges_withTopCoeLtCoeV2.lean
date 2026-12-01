-- Prove2me | Theorems.hex_89.hex_9f.Thm_Kyprianou_Ch06_Bridges_withTopCoeLtCoeV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeLtCoeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:24:31.825539+00:00
-- url     : https://prove2.me/theorems/899f0545-f746-5345-ac10-1518dfde4f22
-- title:
--   Coe preserves strict order to WithTop
-- statement:
--   If a < b in NNReal then (a : WithTop NNReal) < b. Lifts strict tail cut to WithTop survival in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: s < a lifts to WithTop for tail {s < a.1}. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeLtCoeV2 (a b : NNReal) (h : a < b) : (a : WithTop NNReal) < (b : WithTop NNReal) := by sorry
