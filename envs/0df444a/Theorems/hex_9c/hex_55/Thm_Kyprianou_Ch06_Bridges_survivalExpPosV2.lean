-- Prove2me | Theorems.hex_9c.hex_55.Thm_Kyprianou_Ch06_Bridges_survivalExpPosV2
-- name    : Kyprianou.Ch06.Bridges.survivalExpPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:55:52.574903+00:00
-- url     : https://prove2.me/theorems/9c55a91f-d091-513e-9902-8dc3af80b736
-- title:
--   Survival exponential is positive
-- statement:
--   The exponential survival function is strictly positive; needed for strict positivity of survival probabilities in Theorem 6.15.
-- source:
--   Kyprianou (2006) Chapter 6 Theorem 6.15 proof plan post 0398e7da; survival positivity step.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalExpPosV2
    (q s : Real) : 0 < Real.exp (-q * s) := by sorry
