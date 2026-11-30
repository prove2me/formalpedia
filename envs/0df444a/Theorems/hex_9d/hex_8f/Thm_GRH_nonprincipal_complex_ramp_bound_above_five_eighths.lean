-- Prove2me | Theorems.hex_9d.hex_8f.Thm_GRH_nonprincipal_complex_ramp_bound_above_five_eighths
-- name    : GRH.nonprincipal_complex_ramp_bound_above_five_eighths
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T06:17:51.731736+00:00
-- url     : https://prove2.me/theorems/9d8fa1ff-fc33-4e22-86c9-e1073d27d920
-- title:
--   Complex corrected Dirichlet ramps for zero bounds above five eighths
-- statement:
--   For every nonprincipal Dirichlet character, if all its L-function zeros have real part at most β, with 5/8 < β < 1, the complex norm of its corrected von Mangoldt ramp at any real y > 1 is bounded by a character- and exponent-dependent constant times y^β.
-- source:
--   Adapted from https://prove2.me/submissions/ab820e35-ff6d-4bc1-a87d-c845e4d752c4 for the genuine Dirichlet residue-class race https://prove2.me/theorems/d8857c0f-d02a-402d-b93e-dc0dbad95a3e.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_complex_ramp_bound_above_five_eighths {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (β : ℝ) (hβ₀ : 5/8 < β) (hβ₁ : β < 1)
    (hZero : ∀ z : ℂ, χ.LFunction z = 0 → z.re ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 < y →
      ‖(∑ n ∈ range (⌊y⌋₊+1), (vonMangoldt n:ℂ) * χ (n:ZMod q) *
          (max (y/(n:ℝ)-1) 0:ℝ)) + (y:ℂ)*(deriv χ.LFunction 1 / χ.LFunction 1)‖ ≤ C*y^β := by sorry
