-- Prove2me | Theorems.hex_8f.hex_6a.Thm_Kyprianou_Ch06_WorkerC_mulAssocRealV2
-- name    : Kyprianou.Ch06.WorkerC.mulAssocRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:47:05.936383+00:00
-- url     : https://prove2.me/theorems/8f6ab42e-9f18-5992-ac22-c6a2b4d31124
-- title:
--   Real multiplication associates
-- statement:
--   Real multiplication associates; supports regrouping of product-law factors for independent marks.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; product regrouping.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.mulAssocRealV2
    (a b c : Real) : (a * b) * c = a * (b * c) := by sorry
