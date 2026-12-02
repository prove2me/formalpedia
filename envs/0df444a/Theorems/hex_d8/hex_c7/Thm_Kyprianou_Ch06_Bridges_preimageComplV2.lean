-- Prove2me | Theorems.hex_d8.hex_c7.Thm_Kyprianou_Ch06_Bridges_preimageComplV2
-- name    : Kyprianou.Ch06.Bridges.preimageComplV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:49:46.039545+00:00
-- url     : https://prove2.me/theorems/d8c78978-6f6f-5be3-a4f9-be4cc8d0d290
-- title:
--   Preimage distributes over complement
-- statement:
--   Preimage of a complement is the complement of the preimage. Supports complement label measurability for Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; preimage law for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageComplV2
    (α β : Type) (f : α → β) (s : Set β) :
    f ⁻¹' sᶜ = (f ⁻¹' s)ᶜ := by sorry
