-- Prove2me | Theorems.hex_d3.hex_d0.Thm_Tarlowski2026_equality_half
-- name    : Tarlowski2026.equality_half
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:12:56.854932+00:00
-- url     : https://prove2.me/theorems/d3d044d4-fc4b-5718-a062-406fb31ad5ef
-- title:
--   Observation 4.2 for b >= 3: some c_t equals 1/2 exactly when b is even
-- statement:
--   For b >= 3 there is a shift t >= 1 with mu_t(N) = 1/2 if and only if b is even.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Observation 4.2 (the b = 2 case needs Cusick's conjecture and is left out)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem equality_half (b : ℕ) (hb : 3 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    (∃ t : ℕ, 1 ≤ t ∧ H t 0 = 1 / 2) ↔ Even b := by
  sorry

end Tarlowski2026
