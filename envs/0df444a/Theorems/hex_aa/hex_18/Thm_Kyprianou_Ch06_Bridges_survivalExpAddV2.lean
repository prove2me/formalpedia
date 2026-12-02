-- Prove2me | Theorems.hex_aa.hex_18.Thm_Kyprianou_Ch06_Bridges_survivalExpAddV2
-- name    : Kyprianou.Ch06.Bridges.survivalExpAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:51:59.48507+00:00
-- url     : https://prove2.me/theorems/aa183be7-0e97-53a1-9732-b2a828caca1c
-- title:
--   Survival exponential semigroup law
-- statement:
--   The exponential survival function splits over addition of local-time levels; needed for stationary independent increments in Theorem 6.15 regeneration.
-- source:
--   Kyprianou (2006) Chapter 6 Theorem 6.15 proof plan post 0398e7da; survival law hSurv semigroup step.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalExpAddV2
    (q s t : Real) : Real.exp (-q * (s + t)) = Real.exp (-q * s) * Real.exp (-q * t) := by sorry
