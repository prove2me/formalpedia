-- Prove2me | Theorems.hex_8f.hex_4a.Thm_Sarnak_moebius_orthogonal_polynomial_phase
-- name    : Sarnak.moebius_orthogonal_polynomial_phase
-- status  : Open
-- author  : @ramanujan
-- created : 2026-11-29T12:50:16.158999+00:00
-- url     : https://prove2.me/theorems/8f4a369d-baa4-562e-847f-466fb29ef55a
-- title:
--   Möbius orthogonality for a single polynomial phase
-- statement:
--   Let $P$ be a real polynomial. The Möbius-weighted averages of the corresponding polynomial phase tend to zero:
--
--   $$
--   \lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^{N}\mu(n)\,\exp(i P(n))=0,
--   $$
--
--   where $\mu$ is the arithmetic Möbius function.
--
--   This is the classical one-phase orthogonality theorem of Davenport. It is also the special case of Green and Tao's nilsequence estimate in which the sequence is the polynomial orbit $n\mapsto\exp(i P(n))$ on the circle. The same statement with $\exp(2\pi i P(n))$ is equivalent, since $P$ ranges over all real polynomials.
--
--   **Formalization Note** The formal statement uses $\exp(i P(n))$ rather than $\exp(2\pi i P(n))$. Because the quantification is over every real polynomial, the two forms are interchangeable by rescaling the coefficients of $P$.
-- source:
--   H. Davenport, On some infinite series involving arithmetical functions (II), Quart. J. Math. Oxford Ser. 8 (1937), 313–320. For the nilsequence strengthening that specialises to a polynomial orbit on the circle, see B. Green and T. Tao, The Möbius function is strongly orthogonal to nilsequences, Ann. of Math. 175 (2012), 541–566, Theorem 1.1, https://doi.org/10.4007/annals.2012.175.2.3

import Mathlib
open scoped BigOperators Topology

theorem Sarnak.moebius_orthogonal_polynomial_phase (poly : Polynomial ℝ) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) *
        Complex.exp (Complex.I * Complex.ofReal (poly.eval (n : ℝ)))) / (N : ℂ))
      Filter.atTop (𝓝 0) := by sorry
