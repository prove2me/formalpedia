-- Prove2me | Theorems.hex_60.hex_d5.Thm_SparseRatInterp_rational_interpolation_min_degree
-- name    : SparseRatInterp.rational_interpolation_min_degree
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T15:18:41.393406+00:00
-- url     : https://prove2.me/theorems/60d5fef4-cc5a-5b45-b834-fc5fc735cb02
-- title:
--   A rational interpolant of minimum denominator degree is already reduced
-- statement:
--   Let f and g be multivariate polynomials of total degree at most d over a field, with g nonzero. At every point x of a product grid where g(x) is nonzero, a candidate pair p,q must fit p(x) = (f(x)/g(x))q(x). Each coordinate grid has more than 3d distinct values. Among nonzero fitting pairs with both total degrees at most d, choose one with minimum denominator total degree. Its denominator is nonzero, pg = fq as polynomials, and every common divisor of p and q is a unit. Thus searching degree cutoffs in the homogeneous system yields a reduced pair directly.
-- source:
--   Chuyoon and Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 #569, Lemma 2.5, §2.1, p. 8. https://eccc.weizmann.ac.il/report/2026/108/. Degree-minimization refinement of the homogeneous interpolation argument.

import Mathlib
open MvPolynomial

namespace SparseRatInterp

theorem rational_interpolation_min_degree {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g p q : MvPolynomial σ K) (hg : g ≠ 0)
    (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d)
    (hdp : p.totalDegree ≤ d) (hdq : q.totalDegree ≤ d)
    (hnz : (p,q) ≠ (0,0))
    (fit : ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
      eval x p = (eval x f / eval x g) * eval x q)
    (minimal : ∀ a b : MvPolynomial σ K, a.totalDegree ≤ d → b.totalDegree ≤ d →
      (a,b) ≠ (0,0) →
      (∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
        eval x a = (eval x f / eval x g) * eval x b) →
      q.totalDegree ≤ b.totalDegree) :
    q ≠ 0 ∧ p * g = f * q ∧ IsRelPrime p q := by sorry

end SparseRatInterp
