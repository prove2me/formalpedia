-- Prove2me | Theorems.hex_bf.hex_b1.Thm_APSCounting893_Main_normalized_implicit_coefficient_truncation
-- name    : APSCounting893.Main.normalized_implicit_coefficient_truncation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:51.116421+00:00
-- url     : https://prove2.me/theorems/bfb14317-b28f-50d5-829a-9d42ee0328ac
-- title:
--   Finite coefficient cutoff for the normalized implicit-function formula
-- statement:
--   Let $H_1,\ldots,H_n$ be polynomials in $(t,x_1,\ldots,x_n)$ over a commutative ring. Assume their constant coefficients vanish and their linear $x$-coefficient matrix is the identity:
--   $$H_j(0,0)=0,\qquad [x_k]H_j=\delta_{jk}.$$
--   Let $\Delta$ be any polynomial in these variables. For every $i$, coefficient order $N$ and exponent vector $b\in\mathbb N^n$ with $|b|>2N$,
--   $$[t^Nx^b]\left(x_i\prod_{j=1}^n(H_j-x_j)^{b_j}\Delta\right)=0.$$
--   Thus terms outside the source's finite range $|b|\le2N$ cannot contribute to its normalized implicit-function coefficient expression. The statement proves this truncation property; the full implicit-function inversion identity is a separate result.
-- source:
--   Derived finite-support step for Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 5.8 and Lemma 5.9, printed p. 36 / PDF p. 38, https://arxiv.org/pdf/2602.17904. This is the explicit |b|≤2N bound used in Lemma 5.9, which is invoked through Corollary 5.13 in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4, pp. 25–26, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
set_option autoImplicit false

theorem APSCounting893.Main.normalized_implicit_coefficient_truncation {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hZero : ∀ j,(H j).coeff 0=0)
    (hJac : ∀ j k : Fin n,(H j).coeff (Finsupp.single k.succ 1)=if j=k then 1 else 0)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N < b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by sorry
