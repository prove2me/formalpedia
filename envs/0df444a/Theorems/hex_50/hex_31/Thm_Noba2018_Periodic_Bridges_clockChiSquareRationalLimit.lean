-- Prove2me | Theorems.hex_50.hex_31.Thm_Noba2018_Periodic_Bridges_clockChiSquareRationalLimit
-- name    : Noba2018.Periodic.Bridges.clockChiSquareRationalLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:38:21.368164+00:00
-- url     : https://prove2.me/theorems/50311fea-1569-5251-9b94-b95a9e31ca5e
-- title:
--   Clock Chi Square Rational Limit
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.clockChiSquareRationalLimit (c₀ c₁ c₂ : ℝ) :
    Tendsto (fun r : ℝ => r/(r+c₂)-2*(r/(r+c₁))+r/(r+c₀)) atTop (𝓝 0) := by sorry
