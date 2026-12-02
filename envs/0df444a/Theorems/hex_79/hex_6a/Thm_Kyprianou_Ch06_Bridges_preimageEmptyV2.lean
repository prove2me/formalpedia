-- Prove2me | Theorems.hex_79.hex_6a.Thm_Kyprianou_Ch06_Bridges_preimageEmptyV2
-- name    : Kyprianou.Ch06.Bridges.preimageEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:22:15.48371+00:00
-- url     : https://prove2.me/theorems/796afc12-d2a4-5599-b4a7-02580cf79f05
-- title:
--   Preimage of empty is empty
-- statement:
--   No point maps into the empty set, so its preimage is empty. Handles empty mark constraints when pulling back through the tail-shift map in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; empty preimage for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageEmptyV2
    (α β : Type) (f : α → β) :
    f ⁻¹' (∅ : Set β) = ∅ := by sorry
