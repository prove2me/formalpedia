-- Prove2me | Theorems.hex_87.hex_f7.Thm_APSCounting893_Main_kronecker_substitution_coefficient
-- name    : APSCounting893.Main.kronecker_substitution_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:54:30.238171+00:00
-- url     : https://prove2.me/theorems/87f79aa4-9bfb-5ab1-88a0-0edfe7076742
-- title:
--   Kronecker substitution preserves every bounded multivariate coefficient
-- statement:
--   Let $p$ be a polynomial in $n$ variables over a commutative semiring, and let $B$ be a positive integer. Suppose every exponent in the support of $p$ is smaller than $B$ in each coordinate. For any exponent vector $e$ satisfying the same coordinate bounds, set
--   $$\kappa_B(e)=\sum_{i=0}^{n-1}e_iB^i,\qquad g(Z)=p(Z,Z^B,\ldots,Z^{B^{n-1}}).$$
--   Then
--   $$[Z^{\kappa_B(e)}]g=[X^e]p.$$
--   This coefficient transport is the algebraic step in reducing multivariate coefficient extraction to univariate extraction. It applies to zero coefficients as well as supported monomials. Choosing $B=D+1$ for a total-degree bound $D$ gives the substitution used in the source interpolation and coefficient-bit arguments.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 3.3 and its proof, PDF p. 22 / printed p. 19, https://arxiv.org/pdf/2602.17904; Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 3.4, coefficient-bit reduction by Kronecker substitution.

import Mathlib
set_option autoImplicit false

theorem APSCounting893.Main.kronecker_substitution_coefficient {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0<B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i<B) (he : ∀ i,e i<B) :
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin n=>(Polynomial.X : Polynomial R)^(B^i.val)) p).coeff
      (∑ i : Fin n,e i*B^i.val)=p.coeff e := by sorry
