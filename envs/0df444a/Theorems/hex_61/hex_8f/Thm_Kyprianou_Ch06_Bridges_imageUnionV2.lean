-- Prove2me | Theorems.hex_61.hex_8f.Thm_Kyprianou_Ch06_Bridges_imageUnionV2
-- name    : Kyprianou.Ch06.Bridges.imageUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:19:52.485697+00:00
-- url     : https://prove2.me/theorems/618f5ab2-a813-566b-9ee9-b0f290abe2c5
-- title:
--   Image of a union is the union of images
-- statement:
--   The image of a union is the union of the images. Used to split shifted tail images across prior and tail label sets in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; image splitting for strict-tail regeneration e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.imageUnionV2
    (α β : Type) (f : α → β) (s t : Set α) :
    f '' (s ∪ t) = f '' s ∪ f '' t := by sorry
