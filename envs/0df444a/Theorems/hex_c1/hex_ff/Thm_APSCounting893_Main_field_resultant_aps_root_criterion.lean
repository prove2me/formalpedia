-- Prove2me | Theorems.hex_c1.hex_ff.Thm_APSCounting893_Main_field_resultant_aps_root_criterion
-- name    : APSCounting893.Main.field_resultant_aps_root_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:32:53.695158+00:00
-- url     : https://prove2.me/theorems/c1ffba13-8220-5f51-bc53-751c83e4e515
-- title:
--   Theorem 5.3: the actual resultant constant-term test for APS in every characteristic
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic. Let the reduced polynomial map $F$, its finite normalization $\pi$, its good open family, and its line direction satisfy Sections 4.1–4.2. Let $Y$ be its actual image closure, $Y_0=Y\cap\pi^{-1}(0)$, and let $\ell_\lambda$ be a linear form injective on $Y_0\cup\{0\}$. For positive homogenizing degrees bounding the actual graph-line equations, form the specified auxiliary resultant $R$. Then
--   $$
--   0\in Y\quad\Longleftrightarrow\quad
--   \left(\operatorname{TC}_t\operatorname{TC}_w\operatorname{TC}_\epsilon R\right)(0)=0.
--   $$
--   This is the APS equivalence (5.6), retaining the actual resultant and image closure. No characteristic lower bound, separability assumption, or bound on input-coordinate poles is required.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 5.3, equation (5.5), printed p. 22; Proposition 4.5, printed p. 18; Lemma 5.2 and equation (5.4), printed p. 21; Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_resultant_aps_root_criterion
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K)
    (hsep : Set.InjOn (fun y : Affine K (F.n+1) => ∑ j, lam j * y j)
      (FieldGeometry.zeroFiber F D.c ∪ {0}))
    (d : Fin (F.n+(F.n+1)) → ℕ) (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha
      (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    (0 : Affine K (F.n+1)) ∈ imageClosure F.F ↔
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
        (nestedTrailing [0,1,2] (auxiliaryResultant F.F D.c D.alpha lam d))).eval 0 = 0 := by sorry
