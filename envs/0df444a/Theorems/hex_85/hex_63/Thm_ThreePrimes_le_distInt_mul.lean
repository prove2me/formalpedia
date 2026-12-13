-- Prove2me | Theorems.hex_85.hex_63.Thm_ThreePrimes_le_distInt_mul
-- name    : ThreePrimes.le_distInt_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:35.700864+00:00
-- url     : https://prove2.me/theorems/856395c6-e25c-5b5a-a03f-390804c51be8
-- title:
--   Multiples of a well-approximated α stay away from integers
-- statement:
--   Let $q \ge 1$, $(a, q) = 1$ and $|\alpha - a/q| \le 1/q^2$. If $d \in \mathbb Z$, $d \ne 0$ and $2|d| \le q$, then $\|\alpha d\| \ge 1/(2q)$, where $\|\cdot\|$ is the distance to the nearest integer.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Spacing.lean#L159-L194

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.le_distInt_mul {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {d : ℤ} (hd0 : d ≠ 0) (hdq : 2 * |d| ≤ q) :
    1 / (2 * q) ≤ distInt (α * d) := by sorry
