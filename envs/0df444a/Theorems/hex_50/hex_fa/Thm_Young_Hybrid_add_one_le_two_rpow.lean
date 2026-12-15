-- Prove2me | Theorems.hex_50.hex_fa.Thm_Young_Hybrid_add_one_le_two_rpow
-- name    : Young.Hybrid.add_one_le_two_rpow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.777476+00:00
-- url     : https://prove2.me/theorems/50faf664-eccf-5529-a396-434e10b31ae9
-- title:
--   Elementary bound a+1 <= c 2^(a eps)
-- statement:
--   $a + 1 \le  c \cdot  2^{a\varepsilon }$ with $c = 1 + 1/(\varepsilon  log 2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Divisor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Divisor.lean#L30-L48

import Mathlib

open Finset Real

theorem Young.Hybrid.add_one_le_two_rpow {ε : ℝ} (hε : 0 < ε) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + 1 / (ε * log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) := by sorry
