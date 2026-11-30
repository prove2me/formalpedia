-- Prove2me | Theorems.hex_94.hex_94.Thm_APSCounting893_Main_normalized_formal_implicit_root_unique
-- name    : APSCounting893.Main.normalized_formal_implicit_root_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:00.402105+00:00
-- url     : https://prove2.me/theorems/9494f3b7-ae96-5102-9583-51a7fd77c965
-- title:
--   Unique formal root of a normalized polynomial system
-- statement:
--   Let $R$ be any commutative ring and let
--   $$H=(H_1,\ldots,H_n)\in R[t][x_1,\ldots,x_n]^n.$$
--   Suppose that the constant terms vanish at $t=0$ and that the matrix of linear coefficients at $t=0$ is the identity:
--   $$H(0,0)=0,\qquad \frac{\partial H_i}{\partial x_j}(0,0)=\delta_{ij}.$$
--   There is a unique vector of formal power series
--   $$\rho(t)\in tR[[t]]^n,\qquad H(t,\rho(t))=0.$$
--   Evaluation uses the canonical inclusion of polynomial coefficients into formal power series. The theorem includes the empty system and imposes no field, characteristic or integral-domain hypothesis on $R$.
--
--   This supplies the actual formal solution used after the source’s inverse-Jacobian normalization, and identifies it uniquely before applying the explicit coefficient formula.
-- source:
--   Derived normalized formal implicit-function theorem supporting Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 5.7 and Definition 5.8, printed pp. 35–36 / PDF pp. 37–38, https://arxiv.org/pdf/2602.17904. Lemma 5.7 cites Eisenbud, Commutative Algebra, Exercise 7.26. The proof uses the Jacobian criterion and adic lifting, as formalized in Mathlib.RingTheory.Smooth.AdicCompletion, exists_mkₐ_comp_eq_of_isAdicComplete, and Mathlib.RingTheory.Unramified.Basic, ext_of_iInf, pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Supporting root existence and uniqueness for the resultant construction used by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Basic
set_option autoImplicit false

theorem APSCounting893.Main.normalized_formal_implicit_root_unique {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) (Polynomial R))
    (hZero : ∀ i,((H i).coeff 0).eval 0=0)
    (hJac : ∀ i j,((H i).coeff (Finsupp.single j 1)).eval 0=if i=j then 1 else 0) :
    ∃! rho : Fin n → PowerSeries R,
      (∀ i,PowerSeries.constantCoeff (rho i)=0) ∧
      ∀ i,MvPolynomial.aeval rho (H i)=0 := by sorry
