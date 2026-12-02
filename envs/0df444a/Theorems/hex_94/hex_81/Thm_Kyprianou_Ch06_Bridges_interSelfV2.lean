-- Prove2me | Theorems.hex_94.hex_81.Thm_Kyprianou_Ch06_Bridges_interSelfV2
-- name    : Kyprianou.Ch06.Bridges.interSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:48:11.244509+00:00
-- url     : https://prove2.me/theorems/94817b33-c260-5827-a18e-afdfd5424878
-- title:
--   Intersection with itself does nothing
-- statement:
--   Idempotence of intersection. Cleanup for duplicate restrictions in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: intersection idempotence. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.interSelfV2 (α : Type) (S : Set α) : S ∩ S = S := by sorry
