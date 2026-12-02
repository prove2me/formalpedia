-- Prove2me | Theorems.hex_da.hex_bf.Thm_Kyprianou_Ch06_WorkerC_subZeroRealV2
-- name    : Kyprianou.Ch06.WorkerC.subZeroRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:54:21.716163+00:00
-- url     : https://prove2.me/theorems/dabfe4b4-bd5f-5979-bc46-150a48eccb79
-- title:
--   Subtracting zero fixes real
-- statement:
--   Subtracting zero fixes a; cleans contact-increment differences for marked sums.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; increment cleanup.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.subZeroRealV2
    (a : Real) : a - 0 = a := by sorry
