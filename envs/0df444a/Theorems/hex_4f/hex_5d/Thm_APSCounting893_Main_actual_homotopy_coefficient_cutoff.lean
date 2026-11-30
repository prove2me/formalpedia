-- Prove2me | Theorems.hex_4f.hex_5d.Thm_APSCounting893_Main_actual_homotopy_coefficient_cutoff
-- name    : APSCounting893.Main.actual_homotopy_coefficient_cutoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:55:23.661206+00:00
-- url     : https://prove2.me/theorems/4f5d9004-2472-5203-b580-125c10000b49
-- title:
--   Finite implicit-function coefficient cutoff for the actual homotopy
-- statement:
--   Let $H(t,x)=(1-t)G(x)+tF(x)$ be the source's polynomial homotopy over a field, with an initial simple root $r$ of $G$ and Jacobian $J=DG(r)$. Let
--   $$Q(t,x)=J^{-1}H(t,x+r),\qquad \Delta(t,x)=\det D_xQ(t,x).$$
--   The parameter and affine variables are retained as actual joint polynomial variables. For every coordinate $i$, order $N$ and exponent vector $b$ with $|b|>2N$,
--   $$[t^Nx^b]\left(x_i\prod_j(Q_j-x_j)^{b_j}\Delta\right)=0.$$
--   This proves the finite range of the actual normalized homotopy summands used in AGS Lemma 5.9, with the actual Jacobian determinant. It does not assert the separate inversion identity that identifies the remaining sum with a power-series root coefficient.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definitions 5.5 and 5.8 and Lemma 5.9, printed pp. 35–36 / PDF pp. 37–38, https://arxiv.org/pdf/2602.17904. The explicit |b|≤2N index bound is the part established here for the actual homotopy and its Jacobian. These constructions enter Corollary 5.13, invoked in Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.actual_homotopy_coefficient_cutoff {K : Type} [Field K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N < b.sum (fun _ k=>k)) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    let P : Fin n → MvPolynomial (Fin (n+1)) K:=fun j=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (fun k : Fin n=>MvPolynomial.X k.succ) (Q j)
    let Delta:=(Matrix.of (fun j k : Fin n=>MvPolynomial.pderiv k.succ (P j))).det
    (MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by sorry
