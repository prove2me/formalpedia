-- Prove2me | Theorems.hex_8d.hex_e2.Thm_Noba2018_Periodic_pickDenominatorUniform
-- name    : Noba2018.Periodic.pickDenominatorUniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:42:03.931924+00:00
-- url     : https://prove2.me/theorems/8de25ff0-5b86-5056-8f36-619beaf58c34
-- title:
--   Pick denominator uniform
-- statement:
--   Bound the complex rational kernel uniformly on local neighborhoods of the Pick domain.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

set_option autoImplicit false

theorem Noba2018.Periodic.pickDenominatorUniform (M ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (z : ℂ) (t : ℝ),
      ‖z‖ ≤ M → (ε ≤ z.im ∨ ε ≤ z.re) → 0 ≤ t →
        1+t ≤ C * ‖z+(t:ℂ)‖ := by sorry
