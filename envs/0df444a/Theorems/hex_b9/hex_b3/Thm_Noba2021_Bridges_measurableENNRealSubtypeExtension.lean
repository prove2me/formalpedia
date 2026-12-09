-- Prove2me | Theorems.hex_b9.hex_b3.Thm_Noba2021_Bridges_measurableENNRealSubtypeExtension
-- name    : Noba2021.Bridges.measurableENNRealSubtypeExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:26:57.842249+00:00
-- url     : https://prove2.me/theorems/b9b3b197-8863-5779-9a38-ad26fa76c907
-- title:
--   Extending measurable nonnegative cash from a path subtype
-- statement:
--   Extend the rational strict-superlevel sets in the ambient measurable space and take a countable supremum of indicators. The path subtype need not itself be a measurable set.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.measurableENNRealSubtypeExtension {α : Type*} [MeasurableSpace α] (S : Set α)
    (f : S → ℝ≥0∞) (hf : Measurable f) :
    ∃ F : α → ℝ≥0∞, Measurable F ∧ ∀ x : S, F x = f x := by sorry
