-- Prove2me | Theorems.hex_b8.hex_05.Thm_Noba2021_Bridges_uniformUnitErrorEnvelope
-- name    : Noba2021.Bridges.uniformUnitErrorEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:18:32.682227+00:00
-- url     : https://prove2.me/theorems/b8054e25-61d5-55fc-b78f-c799b6864f93
-- title:
--   Uniform small-time generator error envelope
-- statement:
--   The supremum of the normalized error over reserve levels defines a nonnegative envelope tending to zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformUnitErrorEnvelope (R : ℝ → ℝ → ℝ)
    (hB : ∀ t, t>0 → t ≤ 1 → BddAbove (range (fun x => |R t x|/t)))
    (h : ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ → ∀ x, |R t x|≤t*ε) :
    ∃ e : ℝ → ℝ,
      (∀ t, 0≤e t) ∧ Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        ∀ t, 0<t → t ≤ 1 → ∀ x, |R t x|≤t*e t := by sorry
