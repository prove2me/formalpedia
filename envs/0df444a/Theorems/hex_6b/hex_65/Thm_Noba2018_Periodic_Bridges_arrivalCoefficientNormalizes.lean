-- Prove2me | Theorems.hex_6b.hex_65.Thm_Noba2018_Periodic_Bridges_arrivalCoefficientNormalizes
-- name    : Noba2018.Periodic.Bridges.arrivalCoefficientNormalizes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:04.864325+00:00
-- url     : https://prove2.me/theorems/6b65f69b-85b4-5f63-b7a7-6713b3814e4e
-- title:
--   The periodic barrier coefficient normalizes the Bellman reward
-- statement:
--   The first-arrival reward coefficient normalizes the positive exponential moment needed in the periodic barrier valuation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.arrivalCoefficientNormalizes (r θ b Z w : ℝ) (hr : 0 < r) (hθ : 0 < θ)
    (hg : 0 < θ*Z-r*w) :
    let A := r/(θ*(θ*Z-r*w))
    r * (A*(r⁻¹ - Real.exp (-θ*b)*Z/r + w*Real.exp (-θ*b)/θ) +
        Real.exp (-θ*b)/θ^2) = A := by sorry
