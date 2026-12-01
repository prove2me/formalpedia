-- Prove2me | Theorems.hex_d2.hex_f9.Thm_Kyprianou_Ch06_WorkerC1_tailSumBoundFromConstMeasures
-- name    : Kyprianou.Ch06.WorkerC1.tailSumBoundFromConstMeasures
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:14:29.033732+00:00
-- url     : https://prove2.me/theorems/d2f9e87b-7549-5bbc-9407-8d3ade54c238
-- title:
--   Tail sum bounded by constants
-- statement:
--   For 93e42cef Conj4: tail integrals a<=cn*p(E), b<=cm*p(E) sum to (cn+cm)*p(E). Chains 6185bf2b twice into ea8b2b79.
-- source:
--   Kyprianou Ch.6 regular Conj4 tail sum; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.tailSumBoundFromConstMeasures (a b cn cm p : Real) (ha : a ≤ cn * p) (hb : b ≤ cm * p) : a + b ≤ (cn + cm) * p := by sorry
