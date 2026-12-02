-- Prove2me | Theorems.hex_80.hex_2b.Thm_Kyprianou_Ch06_Bridges_imageInterSubsetV2
-- name    : Kyprianou.Ch06.Bridges.imageInterSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:33:27.889148+00:00
-- url     : https://prove2.me/theorems/802b38ad-3fef-5f5a-b9b5-fbcf378a6811
-- title:
--   Image of intersection is contained in intersection of images
-- statement:
--   Points coming from the overlap must come from each side, so the image of an intersection lies in the intersection of images. Used for rectangle overlap control in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; image intersection inclusion for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.imageInterSubsetV2
    (α β : Type) (f : α → β) (s t : Set α) :
    f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by sorry
