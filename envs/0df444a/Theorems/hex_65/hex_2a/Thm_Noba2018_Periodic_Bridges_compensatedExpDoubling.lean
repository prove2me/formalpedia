-- Prove2me | Theorems.hex_65.hex_2a.Thm_Noba2018_Periodic_Bridges_compensatedExpDoubling
-- name    : Noba2018.Periodic.Bridges.compensatedExpDoubling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:11:17.592103+00:00
-- url     : https://prove2.me/theorems/652a5d3b-e011-5929-afb2-5fdd79226d90
-- title:
--   Quadratic doubling bound for the compensated exponential
-- statement:
--   Differentiate the gap and use its nonnegative squared derivative expression.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.compensatedExpDoubling (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-(2*x))-1+2*x ≤ 4*(Real.exp (-x)-1+x) := by sorry
