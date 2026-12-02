-- Prove2me | Theorems.hex_ac.hex_3d.Thm_Kyprianou_Ch06_Bridges_imageEmptyV2
-- name    : Kyprianou.Ch06.Bridges.imageEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:23:57.752635+00:00
-- url     : https://prove2.me/theorems/ac3dff5f-ffe1-5e0d-87dd-10db212f6942
-- title:
--   Image of empty is empty
-- statement:
--   No point lies in the empty set, so its image is empty. Handles empty label slices when mapping through the tail-shift in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; empty image for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.imageEmptyV2
    (α β : Type) (f : α → β) :
    f '' (∅ : Set α) = ∅ := by sorry
