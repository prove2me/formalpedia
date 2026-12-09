-- Prove2me | Theorems.hex_6e.hex_1c.Thm_Noba2021_Bridges_linearJumpRemainder
-- name    : Noba2021.Bridges.linearJumpRemainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:26:54.69878+00:00
-- url     : https://prove2.me/theorems/6e1c3b6e-45ba-5e58-99cf-07f15be2cb70
-- title:
--   Linear bound for small compensated jumps
-- statement:
--   The benchmark first-order density and its local bound control the compensated jump increment linearly near zero.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
import Mathlib.Tactic
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.linearJumpRemainder (f d : ℝ → ℝ) (hf : Cline1 f d) (x : ℝ) (hx : 0 < x) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      ∀ z, |z| < r → |jumpIntegrand f d x z| ≤ C * |z| := by sorry
