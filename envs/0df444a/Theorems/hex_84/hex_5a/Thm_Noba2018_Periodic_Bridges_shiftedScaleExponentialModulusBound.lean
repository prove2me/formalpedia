-- Prove2me | Theorems.hex_84.hex_5a.Thm_Noba2018_Periodic_Bridges_shiftedScaleExponentialModulusBound
-- name    : Noba2018.Periodic.Bridges.shiftedScaleExponentialModulusBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:37:50.383349+00:00
-- url     : https://prove2.me/theorems/845a3eb0-dcad-5fbd-874e-e0ed12d98f15
-- title:
--   Shifted Scale Exponential Modulus Bound
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open Set
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.shiftedScaleExponentialModulusBound (W : ℝ → ℝ) (x s M : ℝ) (hx : 0 ≤ x)
    (hW : ∀ z ≥ 0, 0 ≤ W z)
    (hG : ∀ z ≥ 0, W z ≤ M*Real.exp (s*z)) :
    ∃ C > 0, ∀ z ≥ -x, |W (x+z)-W x| ≤ C*(1+Real.exp (s*z)) := by sorry
