-- Prove2me | Theorems.hex_d7.hex_9d.Thm_APSCounting893_Main_normalized_homotopy_coefficients
-- name    : APSCounting893.Main.normalized_homotopy_coefficients
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:35.610299+00:00
-- url     : https://prove2.me/theorems/d79d9c26-db4f-572a-abad-7c81d1a3ac5d
-- title:
--   Origin normalization of the actual polynomial homotopy
-- statement:
--   Let $G,F$ be square polynomial systems over a field $K$, let $r$ be a root of $G$, and suppose $J=DG(r)$ has nonzero determinant. Form the source's actual homotopy
--   $$H(t,x)=(1-t)G(x)+tF(x),$$
--   and its shifted and scaled system
--   $$Q(t,x)=J^{-1}H(t,x+r).$$
--   The coefficients in the $x$ variables are polynomials in $t$. Their specializations satisfy
--   $$([1]_x Q_i)(0)=0,\qquad ([x_k]_x Q_i)(0)=\delta_{ik}.$$
--   Thus the constant vector and the $x$-Jacobian at the joint origin $(t,x)=(0,0)$ have exactly the normalization required by the explicit implicit-function coefficient formula. This statement keeps the parameter polynomial and does not assume a power-series root or an inversion formula.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definitions 5.5 and 5.8, printed pp. 35–36 / PDF pp. 37–38, immediately before Lemma 5.9, https://arxiv.org/pdf/2602.17904. These are the actual homotopy and inverse-Jacobian normalization used by Corollary 5.13, invoked in Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.normalized_homotopy_coefficients {K : Type} [Field K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    (∀ i,Polynomial.eval 0 ((Q i).coeff 0)=0) ∧
      ∀ i k,Polynomial.eval 0 ((Q i).coeff (Finsupp.single k 1))=if i=k then 1 else 0 := by sorry
