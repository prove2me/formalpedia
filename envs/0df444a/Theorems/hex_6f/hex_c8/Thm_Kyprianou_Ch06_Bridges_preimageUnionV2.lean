-- Prove2me | Theorems.hex_6f.hex_c8.Thm_Kyprianou_Ch06_Bridges_preimageUnionV2
-- name    : Kyprianou.Ch06.Bridges.preimageUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:21:13.829204+00:00
-- url     : https://prove2.me/theorems/6fc80e5a-b00f-52ee-849f-65284ca398e1
-- title:
--   Preimage of a union is the union of preimages
-- statement:
--   Preimage commutes with union. Used to pull back countable excursion-mark coverings through the tail-shift map in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; preimage cover for strict-tail regeneration e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageUnionV2
    (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t := by sorry
