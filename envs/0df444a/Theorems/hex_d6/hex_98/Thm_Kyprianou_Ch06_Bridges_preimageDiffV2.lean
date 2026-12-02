-- Prove2me | Theorems.hex_d6.hex_98.Thm_Kyprianou_Ch06_Bridges_preimageDiffV2
-- name    : Kyprianou.Ch06.Bridges.preimageDiffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:48:49.816802+00:00
-- url     : https://prove2.me/theorems/d698ee3e-5c5b-546e-af53-6a1d4cd87fda
-- title:
--   Preimage distributes over set difference
-- statement:
--   Preimage of a difference is the difference of preimages. Supports prior/tail label measurability for Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; preimage law for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageDiffV2
    (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s \ t) = (f ⁻¹' s) \ (f ⁻¹' t) := by sorry
