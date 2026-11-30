-- Prove2me | Theorems.hex_a0.hex_cb.Thm_XerothNullConeClosedCut_abel_closed_cut_opposite_iterated_limits
-- name    : XerothNullConeClosedCut.abel_closed_cut_opposite_iterated_limits
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-29T01:26:48.952361+00:00
-- url     : https://prove2.me/theorems/a0cb20b4-86ef-5b89-a815-da539f19f2de
-- title:
--   Opposite iterated limits of a regulated closed cap on one fixed cycle family
-- statement:
--   On the two-area cut model with equal weights and eight lower labels per upper label, damp each multiplicity-j cap column by the square root of q^j. Let q=1−1/(m+2), and write S(m,N) for the geometric sum through N−1. Divided by the positive cap-weight and reference-signal factor, the unnormalized signed closed amplitude for N fixed complete cycles is [3S(m,N)−S(m,8N)]/2. At fixed damping its infinite-cut value is m+2. At fixed cut its zero-damping value is −5N/2. The successive limits therefore have opposite infinite signs. This is a matched finite-regulator control in an operator model, not a gravitational path integral.
-- source:
--   Wang, Theorem 2, https://doi.org/10.5281/zenodo.24571102; Chandrasekaran arXiv:2611.34924v1, Sect. 5.2 Eq. (5.38); Candler, Sect. 4.4, https://doi.org/10.5281/zenodo.24618332. New Abel damping of the same cap in the cut and the uncut contractions.

import Mathlib

open Finset Filter Topology

theorem XerothNullConeClosedCut.abel_closed_cut_opposite_iterated_limits :
    let q : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
    let S : ℕ → ℕ → ℝ := fun m N => ∑ j ∈ range N, (q m)^j
    let Z : ℕ → ℕ → ℝ := fun m N => (3 * S m N - S m (8*N))/2
    (∀ m, Tendsto (Z m) atTop (𝓝 ((m:ℝ)+2))) ∧
    (∀ N, Tendsto (fun m => Z m N) atTop (𝓝 (-(5/2:ℝ)*N))) ∧
    Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop ∧
    Tendsto (fun N : ℕ => -(5/2:ℝ)*N) atTop atBot := by sorry
