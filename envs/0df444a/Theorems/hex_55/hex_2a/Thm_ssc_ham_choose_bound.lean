-- Prove2me | Theorems.hex_55.hex_2a.Thm_ssc_ham_choose_bound
-- name    : ssc_ham_choose_bound
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:43.595403+00:00
-- url     : https://prove2.me/theorems/552ae737-af1d-57d3-b650-ce14b57257d0
-- title:
--   Binomial estimate with the exponential constant
-- statement:
--   For 0 < ell <= n, binom(n,ell) is bounded above by (exp(1)n/ell) to the ell.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Mathlib.Analysis.Complex.ExponentialBounds

open Ssc Ssc.HamCuts

theorem ssc_ham_choose_bound (n ell : ℕ) (pos : 0<ell) (upper : ell≤n) :
    (n.choose ell : ℝ) ≤ (Real.exp 1 * n / ell)^ell := by sorry
