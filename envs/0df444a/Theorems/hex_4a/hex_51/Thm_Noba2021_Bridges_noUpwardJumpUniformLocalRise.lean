-- Prove2me | Theorems.hex_4a.hex_51.Thm_Noba2021_Bridges_noUpwardJumpUniformLocalRise
-- name    : Noba2021.Bridges.noUpwardJumpUniformLocalRise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:23:30.933167+00:00
-- url     : https://prove2.me/theorems/4a5161a1-3ef0-54d1-b3d1-58ffb009ae26
-- title:
--   No upward jumps implies uniformly small upward variations over short intervals
-- statement:
--   Use neighborhoods from left and right limits and a compact-interval Lebesgue number to bound every short positive increment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Noba2021.Bridges.noUpwardJumpUniformLocalRise (f L : ℝ → ℝ) (T : ℝ)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hl : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (L x)))
    (hNo : ∀ x∈Icc (0:ℝ) T, f x≤L x)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ > 0, ∀ s t : ℝ, s∈Icc 0 T → t∈Icc 0 T → s≤t → t-s<δ → f t-f s<ε := by sorry
