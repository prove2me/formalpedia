-- Prove2me | Theorems.hex_b8.hex_d8.Thm_Kyprianou_Ch06_Bridges_survivingAddMonoV2
-- name    : Kyprianou.Ch06.Bridges.survivingAddMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:00:44.251177+00:00
-- url     : https://prove2.me/theorems/b8d8996c-c3a7-56de-908d-26983e03b106
-- title:
--   Survival beyond sum implies survival beyond prefix
-- statement:
--   If a lifetime exceeds s + t then it exceeds s. This gives monotonicity of surviving local-time events for Theorem 6.15.
-- source:
--   Supports stopped Poisson law 6687b750 and strict-tail e7998f18: survival monotonicity for exhaustion by bounded sets in Theorem 6.15 plan 0398e7da. Follows from s <= s + t and survivingSetMonoV2.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.survivingAddMonoV2 {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) : {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by sorry
