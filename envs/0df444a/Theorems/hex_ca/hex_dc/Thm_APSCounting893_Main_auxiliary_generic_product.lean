-- Prove2me | Theorems.hex_ca.hex_dc.Thm_APSCounting893_Main_auxiliary_generic_product
-- name    : APSCounting893.Main.auxiliary_generic_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:21:06.050667+00:00
-- url     : https://prove2.me/theorems/cadc3adf-45c3-5578-8103-255432ac4f73
-- title:
--   Positive generic-fiber product for the actual auxiliary resultant in every characteristic
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic, and interpret $t$ in the actual algebraic Laurent closure $E=\overline{K((t))}$ with fixed extended valuation data. Let $F$, the normalization, the finite open family, and the direction $\alpha$ satisfy Sections 4.1–4.2. Let $d_i>0$ bound the degrees of the actual square graph-line equations $g_i$. For any output linear form $\ell_\lambda(y)=\sum_j\lambda_jy_j$, let $R(\epsilon,w,t,T)$ be the specified auxiliary resultant of the homogenized perturbed equations and the quadratic infinity filter. There is a finite nonempty set $S$ equal to the actual solution set of equations (4.1) over $E$, and
--   $$
--   \bigl(\mathrm{TC}_w\mathrm{TC}_{\epsilon}R\bigr)(t,T)
--   =c\prod_{z\in S}\bigl(T-\ell_\lambda(z_y)\bigr)^{M_z},
--   \qquad c\ne0,\quad M_z>0.
--   $$
--   Here $z_y$ denotes the output-coordinate block of the graph point $z$. The formal extraction uses the coefficient, rather than the coefficient multiplied by its extracted monomial. This is the intermediate finite-generic-fiber product in Lemma 5.2, before the final $t$ residue extraction. Input-coordinate poles and inseparability are allowed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, equations (4.1), printed p. 17, Lemma 5.2 and the product preceding equation (5.4), printed pp. 21–22, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The actual auxiliary resultant is retained.

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.auxiliary_generic_product
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K) (d : Fin (F.n+(F.n+1)) → ℕ)
    (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    ∃ (S : Finset (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K))
      (M : (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) → ℕ)
      (c : AlgebraicLaurentField K),
      c ≠ 0 ∧ S.Nonempty ∧
      (S : Set _) = {z | ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0} ∧
      (∀ z ∈ S, 0 < M z) ∧
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp (LaurentValuationData.constantEmbedding K))
        (fun j : Fin 2 => if j = 0 then Polynomial.C V.parameter.val else Polynomial.X)
        (MvPolynomial.finSuccEquiv K 2
          (MvPolynomial.finSuccEquiv K 3
            (auxiliaryResultant F.F D.c D.alpha lam d)).trailingCoeff).trailingCoeff =
        Polynomial.C c * ∏ z ∈ S,
          (Polynomial.X - Polynomial.C
            (∑ j : Fin (F.n+1),
              LaurentValuationData.constantEmbedding K (lam j) * z (j.natAdd F.n))) ^ M z := by sorry
