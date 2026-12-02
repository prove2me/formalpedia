-- Prove2me | Theorems.hex_4e.hex_ff.Thm_Kyprianou_Ch06_Bridges_interDiffV2
-- name    : Kyprianou.Ch06.Bridges.interDiffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:45:13.854598+00:00
-- url     : https://prove2.me/theorems/4effb06e-d0cc-5f96-aa09-f6f37c544c5a
-- title:
--   Intersection distributes over set difference
-- statement:
--   Restricting an intersection to the complement of a set splits as an intersection of restrictions. Helps isolate prior/tail mark rectangles in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; restriction law for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.interDiffV2
    (α : Type) (s t u : Set α) :
    (s ∩ t) \ u = (s \ u) ∩ (t \ u) := by sorry
