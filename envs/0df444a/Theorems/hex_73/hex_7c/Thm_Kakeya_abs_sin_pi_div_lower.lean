-- Prove2me | Theorems.hex_73.hex_7c.Thm_Kakeya_abs_sin_pi_div_lower
-- name    : Kakeya.abs_sin_pi_div_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:37:44.71466+00:00
-- url     : https://prove2.me/theorems/737c0fa4-f2e3-5d7c-b470-a3eefdcf7219
-- title:
--   abs sin pi div lower — abs sin pi div lower
-- statement:
--   For a positive natural number $N$ and $0\le x\le N$, prove $2\min(x,N-x)/N\le\sin(\pi x/N)$. The right-hand sine is nonnegative on this interval.
--
--   **Formalization Note** This is the `Kakeya.abs_sin_pi_div_lower` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Angle.lean`, lines 8–32. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib


open MeasureTheory Set

lemma Kakeya.abs_sin_pi_div_lower {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ N) :
    2 * min x (N - x) / N ≤ Real.sin (Real.pi * x / N) := by sorry
