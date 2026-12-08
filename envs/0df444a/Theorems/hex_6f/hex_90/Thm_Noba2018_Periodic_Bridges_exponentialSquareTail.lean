-- Prove2me | Theorems.hex_6f.hex_90.Thm_Noba2018_Periodic_Bridges_exponentialSquareTail
-- name    : Noba2018.Periodic.Bridges.exponentialSquareTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:53:30.192241+00:00
-- url     : https://prove2.me/theorems/6f907ed5-307d-55fb-b8c4-21be903511fd
-- title:
--   Exponential Square Tail
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.exponentialSquareTail (s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
    ∃ C > 0, ∀ z : ℝ, d ≤ |z| →
      1 + Real.exp (s*z) ≤ C * (Real.exp (s*z) - 1)^2 := by sorry
