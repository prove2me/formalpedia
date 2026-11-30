-- Prove2me | Theorems.hex_90.hex_c3.Thm_APSCounting893_Main_implicit_root_numerator_degree
-- name    : APSCounting893.Main.implicit_root_numerator_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:16:26.837443+00:00
-- url     : https://prove2.me/theorems/90c3199d-d4fa-574d-a523-2fbcdd13ed8f
-- title:
--   Finite interpolation box for the implicit-root numerator
-- statement:
--   Let $P_0,\ldots,P_{n-1}$ be rational polynomials in the joint coordinates $Z_0,\ldots,Z_n$, with total degrees at most $d+1$. Differentiate only in the affine coordinates $Z_1,\ldots,Z_n$, and let
--   $$\Delta=\det\left(\frac{\partial P_j}{\partial Z_{k+1}}\right)_{j,k<n}.$$
--   For a selected affine index $i$ and nonnegative exponents $b_j$ with $\sum_jb_j\le2N$, put
--   $$R=Z_{i+1}\prod_{j<n}(P_j-Z_{j+1})^{b_j}\Delta.$$
--   Then
--   $$\deg R\le1+2N(d+1)+nd.$$
--   Consequently every exponent in the support of $R$ is strictly below $2+2N(d+1)+nd$ in every coordinate.
--
--   This gives a finite coordinate box for exact interpolation of the actual polynomial numerator in the implicit-root coefficient formula. It applies to the actual normalized homotopy once its degree bound is known.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.9, printed p. 36 (PDF p. 38), for the actual implicit-root numerator, and Lemma 5.11 proof, printed pp. 38–39 (PDF pp. 40–41), computing its actual coefficients by interpolation for multi-indices of weight at most 2N. The explicit box here follows by counting degrees of the source numerator. https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false

theorem APSCounting893.Main.implicit_root_numerator_degree {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) ℚ) (i : Fin n)
    (b : Fin n → ℕ) (d N : ℕ)
    (hP : ∀ j,(P j).totalDegree ≤ d+1)
    (hB : (∑ j : Fin n,b j) ≤ 2*N) :
    let Delta:=(Matrix.of (fun j k : Fin n=>MvPolynomial.pderiv k.succ (P j))).det
    let R:=MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^(b j))*Delta
    R.totalDegree ≤ 1+2*N*(d+1)+n*d ∧
      ∀ e∈R.support,∀ k,e k < 2+2*N*(d+1)+n*d := by sorry
