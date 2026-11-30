-- Prove2me | Theorems.hex_4c.hex_06.Thm_APSCounting893_Main_inverse_jacobian_normalization
-- name    : APSCounting893.Main.inverse_jacobian_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:04.375745+00:00
-- url     : https://prove2.me/theorems/4c06c766-6771-52f9-a627-59c09aa8f7de
-- title:
--   Translation and inverse-Jacobian normalization at a simple root
-- statement:
--   Let $H=(H_1,\ldots,H_n)$ be a polynomial system over a field $K$, and let $r\in K^n$ satisfy $H(r)=0$. Suppose its actual Jacobian $J=(\partial_jH_i(r))$ has nonzero determinant. Define
--   $$\widetilde H(x)=J^{-1}H(x+r).$$
--   Then
--   $$[1]\widetilde H_i=0,\qquad [x_k]\widetilde H_i=\delta_{ik}.$$
--   Moreover the complete zero sets correspond by translation:
--   $$\widetilde H(x)=0\iff H(x+r)=0.$$
--   This justifies the zero-constant and identity-linear normalization used before the source's explicit implicit-function coefficient formula. The Jacobian is computed from the actual polynomial derivatives and its inverse is the ordinary matrix inverse.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 5.8 and the paragraph preceding Lemma 5.9, printed p. 36 / PDF p. 38, https://arxiv.org/pdf/2602.17904. Translation by an initial root and scaling by its inverse Jacobian are the normalization used there; the stated zero-locus equivalence is the direct invertible-linear-system consequence. This feeds Corollary 5.13, invoked in Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.inverse_jacobian_normalization {K : Type} [Field K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (H j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))
    (∀ i,(shiftScalePolynomialSystem H r J⁻¹ i).coeff 0=0) ∧
      (∀ i k,(shiftScalePolynomialSystem H r J⁻¹ i).coeff (Finsupp.single k 1)=if i=k then 1 else 0) ∧
      ∀ x : Fin n → K,
        (∀ i,MvPolynomial.eval x (shiftScalePolynomialSystem H r J⁻¹ i)=0) ↔
          ∀ i,MvPolynomial.eval (fun j=>x j+r j) (H i)=0 := by sorry
