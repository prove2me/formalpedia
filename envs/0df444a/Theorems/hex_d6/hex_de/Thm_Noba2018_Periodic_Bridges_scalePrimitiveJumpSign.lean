-- Prove2me | Theorems.hex_d6.hex_de.Thm_Noba2018_Periodic_Bridges_scalePrimitiveJumpSign
-- name    : Noba2018.Periodic.Bridges.scalePrimitiveJumpSign
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:35.662218+00:00
-- url     : https://prove2.me/theorems/d6de008d-2795-50ca-a6d0-d687b0b92b8a
-- title:
--   Signs of small and large jumps of a scale primitive
-- statement:
--   Integrate the increasing scale between the post-jump and pre-jump reserves.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scalePrimitiveJumpSign (A : ℝ → ℝ) (hA : Monotone A) (hn : ∀ x, 0 ≤ A x)
    (hD : ∀ x > 0, deriv (Wbar A) x = A x) :
    Monotone (Wbar A) ∧
    ∀ x > 0, ∀ z < 0,
      (if -1 < z then 0 ≤ SpectrallyNegativeLevy.generatorIntegrand (Wbar A) x z
                 else SpectrallyNegativeLevy.generatorIntegrand (Wbar A) x z ≤ 0) := by sorry
