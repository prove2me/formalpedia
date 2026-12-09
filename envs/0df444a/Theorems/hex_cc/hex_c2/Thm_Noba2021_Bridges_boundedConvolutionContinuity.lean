-- Prove2me | Theorems.hex_cc.hex_c2.Thm_Noba2021_Bridges_boundedConvolutionContinuity
-- name    : Noba2021.Bridges.boundedConvolutionContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:38:18.744955+00:00
-- url     : https://prove2.me/theorems/ccc2cf0a-9f6f-525d-922a-fe989d2a0be0
-- title:
--   Convolution of an integrable function with a bounded almost-everywhere continuous function
-- statement:
--   Use dominated convergence with the integrable factor fixed and translated discontinuities null.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.boundedConvolutionContinuity (f g : ℝ → ℝ) (hf : Integrable f) (hg : Measurable g)
    (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C) (E : Set ℝ) (hE : E.Countable)
    (hgc : ∀ t ∉ E, ContinuousAt g t) :
    Continuous (fun x => ∫ t : ℝ, f t * g (x-t)) := by sorry
