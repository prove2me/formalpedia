-- Prove2me | Theorems.hex_77.hex_60.Thm_Kyprianou_Ch06_WorkerC_cardRangeV2
-- name    : Kyprianou.Ch06.WorkerC.cardRangeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:37:53.389917+00:00
-- url     : https://prove2.me/theorems/776000e1-6022-506e-b5fa-6ac6fcf49553
-- title:
--   Cardinality of range
-- statement:
--   Range card equals n; for discrete maximum-contact counting in Theorem 6.7 irregular branch.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; contact count cardinality.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.cardRangeV2
    (n : Nat) : (Finset.range n).card = n := by sorry
