-- Prove2me | Theorems.hex_98.hex_e9.Thm_CubicExponentialSum_prime_gap
-- name    : CubicExponentialSum.prime_gap
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T09:33:14.833653+00:00
-- url     : https://prove2.me/theorems/98e9b6ee-6c74-5fe6-8593-5f56341082af
-- title:
--   A uniform gap for complete cubic sums at split primes
-- statement:
--   Let $p$ be a prime with $p\equiv 1\pmod 3$ and let $a\in\mathbb F_p^\times$. Write $e_p(t)=\exp(2\pi i\widetilde t/p)$, where $\widetilde t$ is any integer representative of $t$, and put
--
--   $$
--   W_p(a)=\sum_{x\in\mathbb F_p} e_p(ax^3).
--   $$
--
--   Then
--
--   $$
--   |W_p(a)|\ge \frac14.
--   $$
--
--   This bound gives a uniform separation from zero for the complete cubic sum at split primes. It is a consequence of the classical cubic period polynomial. The accompanying proof uses counts of solutions of a ternary cubic.
--
--   Classical references are [Berndt and Evans, *Sums of Gauss, Jacobi, and Jacobsthal* (1979), Theorems 3.4 and 3.6](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11), and [Cohen, *The Number of Solutions of Certain Cubic Congruence* (1955), Lemma 1 and Theorem 2](https://msp.org/pjm/1955/5-6/pjm-v5-n6-p05-p.pdf#page=3).
--
--   The [conditional RSA-1024 corollary](https://prove2.me/theorems/d4f1313c-64ea-5016-bf5d-19a0223a17ca) uses this bound with the Chinese remainder theorem. Given an approximation with absolute error below $1/32$, the corollary characterizes divisibility of the Carmichael function by $3$.
-- source:
--   Bruce C. Berndt and Ronald J. Evans, Sums of Gauss, Jacobi, and Jacobsthal, J. Number Theory 11 (1979), 349–398, Theorems 3.4 and 3.6 (bound is a corollary), https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
open scoped BigOperators

theorem CubicExponentialSum.prime_gap (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) :
    (1 / 4 : ℝ) ≤ ‖∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 3)‖ := by sorry
