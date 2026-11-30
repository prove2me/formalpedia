-- Prove2me | Theorems.hex_ad.hex_d0.Thm_GRH_nonprincipal_abel_mangoldt_slope_linear_error
-- name    : GRH.nonprincipal_abel_mangoldt_slope_linear_error
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:49:09.148244+00:00
-- url     : https://prove2.me/theorems/add0c904-f8c7-4a8d-86a1-a6344e6a37fe
-- title:
--   The nonprincipal damped von Mangoldt slope has linear error at the boundary
-- statement:
--   For every fixed nonprincipal Dirichlet character, the absolutely convergent real von Mangoldt series with exponent 1+u differs from the negative real logarithmic derivative at one by at most C times u, for all sufficiently small positive u.
-- source:
--   Mathlib Dirichlet, DirichletContinuation and Nonvanishing at revision 0df444a360eaa60ab8c11dca51a86af692955474. Application to https://prove2.me/theorems/ba6d43a5-a1ac-42c8-9d2e-bf1831d487db.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_abel_mangoldt_slope_linear_error (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ u : ℝ, 0 < u → u < ε →
      let f := fun n : ℕ => vonMangoldt n * (χ (n : ZMod q)).re * (n : ℝ)^(-u) / n
      Summable f ∧ |(∑' n : ℕ, f n) + (deriv χ.LFunction 1 / χ.LFunction 1).re| ≤ C*u := by sorry
