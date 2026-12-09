-- Prove2me | Theorems.hex_85.hex_dd.Thm_Noba2021_Bridges_stieltjesSingularOtherJumpZeroAE
-- name    : Noba2021.Bridges.stieltjesSingularOtherJumpZeroAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:30.434197+00:00
-- url     : https://prove2.me/theorems/85dd2bf6-fce2-5e9b-b891-04a2f4a0266e
-- title:
--   Mutually singular regulators have no common jump at charged times
-- statement:
--   On a full-mass subset for one regulator, every singleton has zero mass for the other.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesSingularOtherJumpZeroAE (A B : StieltjesFunction ℝ) (h : A.measure ⟂ₘ B.measure) :
    ∀ᵐ t ∂A.measure, B t-Function.leftLim B t=0 := by sorry
