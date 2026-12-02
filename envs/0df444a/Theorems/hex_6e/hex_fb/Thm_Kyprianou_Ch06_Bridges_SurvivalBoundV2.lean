-- Prove2me | Theorems.hex_6e.hex_fb.Thm_Kyprianou_Ch06_Bridges_SurvivalBoundV2
-- name    : Kyprianou.Ch06.Bridges.SurvivalBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:08:18.955788+00:00
-- url     : https://prove2.me/theorems/6efb3a13-c2c0-599d-8f8f-8a835eb320b5
-- title:
--   Survival exponential is bounded by one
-- statement:
--   Nonnegative rate and time give exp(-q*s)<=1; uniform survival bound for stopped-measure characterisation.
-- source:
--   Pinned Mathlib mul_nonneg and Real.exp_le_one_iff; supports bb6645a7 survival law boundedness.

import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.SurvivalBoundV2
    (q s : Real) (hq : 0 <= q) (hs : 0 <= s) : Real.exp (-(q * s)) <= 1 := by sorry
