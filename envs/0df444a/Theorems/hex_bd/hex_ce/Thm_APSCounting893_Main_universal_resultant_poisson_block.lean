-- Prove2me | Theorems.hex_bd.hex_ce.Thm_APSCounting893_Main_universal_resultant_poisson_block
-- name    : APSCounting893.Main.universal_resultant_poisson_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:34:46.276386+00:00
-- url     : https://prove2.me/theorems/bdce5207-a5d7-4368-9138-1434ed949c9c
-- title:
--   Poisson block product for the actual normalized resultant
-- statement:
--   Let $K$ be an algebraically closed field of characteristic zero. Fix positive degrees $d_0,\ldots,d_n$, an index $i$, and homogeneous forms $F_j$ of degree $d_j$ for $j\ne i$. Let $P$ be a finite set of points, each normalized by $p_i=1$, such that every $F_j$ with $j\ne i$ vanishes at every point of $P$, and
--   $$|P|=\prod_{j\ne i}d_j.$$
--   For every homogeneous form $\phi$ of degree $d_i$, the actual normalized universal integer resultant satisfies
--   $$\operatorname{Res}_d(F[i\leftarrow\phi])
--   =\operatorname{Res}_d(F[i\leftarrow X_i^{d_i}])
--   \prod_{p\in P}\phi(p).$$
--
--   This is the simple-root block product underlying the source's Poisson formula. It applies over the algebraic closure of a characteristic-zero formal-series fraction field, so the factors can be actual lifted formal roots. The resultant here is the independently specified normalized universal polynomial; no product factorization is assumed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Theorem 4.3, printed pp. 23–24 (PDF pp. 25–26), and its application in Lemma 5.6, printed pp. 35–36 (PDF pp. 37–38), https://arxiv.org/pdf/2602.17904; Cox–Little–O’Shea, Using Algebraic Geometry, Chapter 3, Section 3, Exercise 8. The block-product proof also adapts the verified Prove2Me theorem MvResultant.poisson_block to the actual APS normalized resultant and arbitrary algebraically closed characteristic-zero fields. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.universal_resultant_poisson_block
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ j,0 < d j) (i : Fin (n+1))
    (F : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hF : ∀ j,j≠i → (F j).IsHomogeneous (d j))
    (P : Finset (Fin (n+1) → K))
    (hCard : P.card=∏ j ∈ Finset.univ.erase i,d j)
    (hP : ∀ p ∈ P,p i=1 ∧ ∀ j,j≠i → MvPolynomial.eval p (F j)=0)
    (phi : MvPolynomial (Fin (n+1)) K) (hPhi : phi.IsHomogeneous (d i)) :
    homogeneousResultant d (Function.update F i phi)=
      homogeneousResultant d (Function.update F i (MvPolynomial.X i^d i))*
        ∏ p ∈ P,MvPolynomial.eval p phi := by sorry
