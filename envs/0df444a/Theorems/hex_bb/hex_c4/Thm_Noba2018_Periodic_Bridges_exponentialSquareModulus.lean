-- Prove2me | Theorems.hex_bb.hex_c4.Thm_Noba2018_Periodic_Bridges_exponentialSquareModulus
-- name    : Noba2018.Periodic.Bridges.exponentialSquareModulus
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:53:55.773196+00:00
-- url     : https://prove2.me/theorems/bbc4d6e7-8ad6-5f0e-b4fa-e20efb07d0b5
-- title:
--   Exponential Square Modulus
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.exponentialSquareModulus (f : ℝ → ℝ) (a s E : ℝ) (hE : 0 < E)
    (hf : ContinuousAt f 0)
    (hGrowth : ∀ z ≥ a, |f z-f 0| ≤ E*(1+Real.exp (s*z)))
    (hTail : ∀ d > 0, ∃ C > 0, ∀ z : ℝ, d ≤ |z| →
      1+Real.exp (s*z) ≤ C*(Real.exp (s*z)-1)^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ z ≥ a, |f z-f 0| ≤ ε+C*(Real.exp (s*z)-1)^2 := by sorry
