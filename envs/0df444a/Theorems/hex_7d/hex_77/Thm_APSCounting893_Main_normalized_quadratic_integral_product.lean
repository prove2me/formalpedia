-- Prove2me | Theorems.hex_7d.hex_77.Thm_APSCounting893_Main_normalized_quadratic_integral_product
-- name    : APSCounting893.Main.normalized_quadratic_integral_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:25:17.653916+00:00
-- url     : https://prove2.me/theorems/7d7707bc-981c-5a6f-85fe-30196bc71c6f
-- title:
--   Resultant product on integral projective representatives
-- statement:
--   Let $K$ be a field, fix the specified extended valuation model on $E=\overline{K((t))}$, and let $G_1,\ldots,G_n\in E[X_0,\ldots,X_n]$ be homogeneous forms of positive degrees $d_1,\ldots,d_n$. Suppose their generic common zero set has no projective point at infinity, and let $S$ be their actual finite affine zero set in the chart $X_0=1$.
--
--   One can choose integral projective representatives $Q_x\in\mathcal O_E^{n+1}$ for every $[1:x]$ with $x\in S$, each having a coordinate equal to $1$, positive integers $\mu_x$, and $c\in E^\times$, such that for every commutative $E$-algebra $A$ and every homogeneous quadratic last form $H$ over $A$,
--   $$
--   \operatorname{Res}(G_1,\ldots,G_n,H)=c\prod_{x\in S}H(Q_x)^{\mu_x}.
--   $$
--
--   Coefficient changes to $A$ are understood in this identity. The same representatives, multiplicities and scalar work for every $A$ and $H$. This uses the actual normalized homogeneous resultant and holds in every characteristic, retaining inseparable multiplicities.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 4.3, printed p. 23, and Lemma 4.7, printed p. 25, https://arxiv.org/abs/2602.17904. The integral representative normalization is the projective factor step in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 5.2 and equation (5.4), printed p. 21, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.normalized_quadratic_integral_product
    (K : Type) [Field K] (D : LaurentValuationData K) (n : ℕ)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K))
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ z : Fin (n+1) → AlgebraicLaurentField K, z 0 = 0 →
      (∀ i, MvPolynomial.eval z (G i) = 0) → z = 0)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0}) :
    ∃ (μ : (Fin n → AlgebraicLaurentField K) → ℕ)
      (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
      (c : AlgebraicLaurentField K), c ≠ 0 ∧ (∀ x ∈ S, 0 < μ x) ∧
      (∀ x, ∃ j, Q x j = 1) ∧
      (∀ x, ∃ a : AlgebraicLaurentField K, a ≠ 0 ∧
        ∀ j, (Q x j).val = a * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra (AlgebraicLaurentField K) A]
        (H : MvPolynomial (Fin (n+1)) A), H.IsHomogeneous 2 →
        homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases H (fun i => MvPolynomial.map (algebraMap (AlgebraicLaurentField K) A) (G i))) =
          algebraMap (AlgebraicLaurentField K) A c * ∏ x ∈ S,
            (MvPolynomial.eval (fun j => algebraMap (AlgebraicLaurentField K) A (Q x j).val) H) ^ μ x := by sorry
