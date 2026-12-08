-- Prove2me | Theorems.hex_83.hex_7c.Thm_Prove2MeBariczPogany_positivity_and_bound
-- name    : Prove2MeBariczPogany.positivity_and_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:31:05.606477+00:00
-- url     : https://prove2.me/theorems/837cad02-59ee-57ac-b607-ec80aef64c0c
-- title:
--   The strict inequality and a positive explicit lower bound
-- statement:
--   For every real ν with absolute value below one half and every n≥2, the nth quotient coefficient minus (ν+1/2)^n is at least (n−1) times the signed raw asymptotic coefficient at ν and n−1, and that lower bound is positive. [Original source](https://link.springer.com/article/10.1007/s00365-023-09627-3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/baricz-pogany-coefficients/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/baricz-pogany-coefficients/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/BariczPogany.lean)
-- source:
--   Baricz and Pogány, Probabilistic and Analytical Aspects of the Symmetric and Generalized Kaiser–Bessel Window Function, §4.4, https://link.springer.com/article/10.1007/s00365-023-09627-3

import Definitions.hex_8c.hex_7d.Def_Prove2MeBariczPogany

open Prove2MeBariczPogany

open scoped BigOperators

theorem Prove2MeBariczPogany.positivity_and_bound (ν : ℝ) (n : ℕ) (_hν : |ν| < 1/2) (_hn : 2 ≤ n) :
    let a := ν+1/2
    let lower := ((n-1 : ℕ) : ℝ)*raw ν (n-1)
    0 < lower ∧ lower ≤ PowerSeries.coeff n (quotient ν) - a^n := by sorry
