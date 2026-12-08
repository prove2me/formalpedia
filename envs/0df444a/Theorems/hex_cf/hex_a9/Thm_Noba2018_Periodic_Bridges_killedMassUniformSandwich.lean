-- Prove2me | Theorems.hex_cf.hex_a9.Thm_Noba2018_Periodic_Bridges_killedMassUniformSandwich
-- name    : Noba2018.Periodic.Bridges.killedMassUniformSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:40:32.782821+00:00
-- url     : https://prove2.me/theorems/cfa9b9f1-7506-535c-82f3-270b37503cb4
-- title:
--   Killed Mass Uniform Sandwich
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedMassUniformSandwich (C : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (a : ℝ)
    (hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 1))
    (hUp : ∀ r > 0, ∀ y ≥ a, C r y ≤ 1)
    (hMon : ∀ r > 0, ∀ y ≥ a, C r a ≤ C r y)
    (hRect : ∀ r > 0, ∀ δ > 0, F δ*(1-Real.exp (-(r*δ))) ≤ C r a) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ≥ a, |C r y-1| < ε := by sorry
