-- Prove2me | Theorems.hex_d0.hex_1b.Thm_ElliottHalberstam_abel_log
-- name    : ElliottHalberstam.abel_log
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:50:09.601247+00:00
-- url     : https://prove2.me/theorems/d01b7a8c-5389-5c79-9553-ba3f1a43a46a
-- title:
--   Abel summation from counts to log-weighted sums
-- statement:
--   For $f : \mathbb{N} \to \mathbb{R}$ with $f(1) = 0$ and $N \ge 2$,
--   $$\sum_{m=1}^{N}f(m)\log m = \Big(\sum_{m=1}^{N}f(m)\Big)\log N - \sum_{n=2}^{N-1}\Big(\sum_{m=1}^{n}f(m)\Big)\big(\log(n+1) - \log n\big).$$
--
--   _Role:_ partial summation used to pass from the $\pi$ form to the $\vartheta$ form.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PartialSummation.lean#L50-L62

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.abel_log (f : ℕ → ℝ) (hf : f 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Ioc 0 N, f m * Real.log m = (∑ m ∈ Ioc 0 N, f m) * Real.log N -
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m) *
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) := by sorry
