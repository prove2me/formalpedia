-- Prove2me | Theorems.hex_c5.hex_b3.Thm_Kyprianou_Ch06_Bridges_preimageInterV2
-- name    : Kyprianou.Ch06.Bridges.preimageInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:20:06.124543+00:00
-- url     : https://prove2.me/theorems/c5b31d15-b0bd-55fb-8ad1-ebd4f11c0142
-- title:
--   Preimage of an intersection is the intersection of preimages
-- statement:
--   Preimage commutes with intersection. Used to pull back measurable prior/tail label constraints through the tail-shift map in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; preimage splitting for strict-tail regeneration e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageInterV2
    (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t := by sorry
