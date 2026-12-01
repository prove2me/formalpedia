-- Prove2me | Theorems.hex_5b.hex_49.Thm_APSCounting893_Main_actual_zero_fiber_resultant_product
-- name    : APSCounting893.Main.actual_zero_fiber_resultant_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:30:07.541049+00:00
-- url     : https://prove2.me/theorems/5b497869-c1a4-5c4e-9b72-5d7728c51c24
-- title:
--   Theorem 5.3: actual zero-fiber resultant product in arbitrary characteristic
-- statement:
--   Let $K$ be algebraically closed, in any characteristic. Let $F$ and the normalization, finite open family, and line direction satisfy Sections 4.1–4.2. For positive homogenizing degrees bounding the actual square graph-line equations, form the specified auxiliary resultant $R(\epsilon,w,t,T)$, using only the output linear form $\ell_\lambda(y)=\sum_j\lambda_jy_j$. If $Y$ is the actual image closure and $Y_0=Y\cap\pi^{-1}(0)$, then $Y_0$ is finite and there exist $a\in K^\times$ and positive integers $M_y$ such that
--   $$
--   R_\ell(T)=\operatorname{TC}_t\operatorname{TC}_w\operatorname{TC}_\epsilon R
--   =a\prod_{y\in Y_0}(T-\ell_\lambda(y))^{M_y},
--   \qquad M_y>0.
--   $$
--   The trailing coefficients discard the extracted parameter monomials. The set in this product is exactly the geometric zero fiber. There is no separability hypothesis or restriction on input-coordinate poles. This is the product identity (5.5), extended as specified in Remark 6.7.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 5.3, equation (5.5), printed p. 22; Proposition 4.5, printed p. 18; Lemma 5.2 and equation (5.4), printed p. 21; Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.actual_zero_fiber_resultant_product
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K) (d : Fin (F.n+(F.n+1)) → ℕ)
    (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    ∃ (Z : Finset (Affine K (F.n+1))) (M : Affine K (F.n+1) → ℕ) (a : K),
      (Z : Set _) = FieldGeometry.zeroFiber F D.c ∧ a ≠ 0 ∧
      (∀ y ∈ Z, 0 < M y) ∧
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
        (nestedTrailing [0,1,2] (auxiliaryResultant F.F D.c D.alpha lam d))) =
        Polynomial.C a * ∏ y ∈ Z,
          (Polynomial.X - Polynomial.C (∑ j : Fin (F.n+1), lam j * y j)) ^ M y := by sorry
