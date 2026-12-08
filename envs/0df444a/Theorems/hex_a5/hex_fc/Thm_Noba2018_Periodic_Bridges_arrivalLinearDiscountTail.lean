-- Prove2me | Theorems.hex_a5.hex_fc.Thm_Noba2018_Periodic_Bridges_arrivalLinearDiscountTail
-- name    : Noba2018.Periodic.Bridges.arrivalLinearDiscountTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:22:35.708163+00:00
-- url     : https://prove2.me/theorems/a5fcd3a2-e07d-5392-9b42-33a88447cdba
-- title:
--   Exponential moment of the immediate surplus excess
-- statement:
--   The positive excess over a nonnegative barrier has an explicit exponential-weighted positive-half-line integral.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.arrivalLinearDiscountTail (θ b : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*max 0 (y-b)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*max 0 (y-b)) = Real.exp (-θ*b)/θ^2 := by sorry
