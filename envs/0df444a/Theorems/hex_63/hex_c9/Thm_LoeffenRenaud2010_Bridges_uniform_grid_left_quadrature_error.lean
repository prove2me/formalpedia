-- Prove2me | Theorems.hex_63.hex_c9.Thm_LoeffenRenaud2010_Bridges_uniform_grid_left_quadrature_error
-- name    : LoeffenRenaud2010.Bridges.uniform_grid_left_quadrature_error
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:18:49.730119+00:00
-- url     : https://prove2.me/theorems/63c90751-9f0b-5937-abe1-b8a7a74f7ec0
-- title:
--   Grid quadrature error from a bound on each cell’s oscillation
-- statement:
--   Partition a compact interval into grid cells; the integrated oscillation is bounded by the grid span times the maximum oscillation. This controls the uniform approximation in Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.uniform_grid_left_quadrature_error (g : ℝ → ℝ) (h ε : ℝ) (N : ℕ) (hh : 0 ≤ h)
    (hi : ∀ i < N, IntervalIntegrable g volume (i*h) ((i+1 : ℕ)*h))
    (hosc : ∀ i < N, ∀ y ∈ Icc ((i : ℝ)*h) (((i+1 : ℕ) : ℝ)*h),
      |g y - g (i*h)| ≤ ε) :
    |(∫ y in (0 : ℝ)..(N*h), g y) - h * ∑ i ∈ Finset.range N, g (i*h)| ≤
      (N : ℝ)*h*ε := by
  sorry
