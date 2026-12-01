-- Prove2me | Theorems.hex_5c.hex_2a.Thm_APSCounting893_Main_polynomial_resultant_trailing_integral_product
-- name    : APSCounting893.Main.polynomial_resultant_trailing_integral_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:34:24.364774+00:00
-- url     : https://prove2.me/theorems/5c2a2988-beb7-546d-a3c7-51760f45fe70
-- title:
--   Trailing coefficient of the actual parameterized resultant
-- statement:
--   Let $K$ be algebraically closed. One extended valuation and residue model on the actual algebraic Laurent field $E=\overline{K((t))}$ has the following property.
--
--   Let $G_1(t),\ldots,G_n(t)\in K[t][X_0,\ldots,X_n]$ be homogeneous forms of positive degrees. Assume their actual generic zero set over $E$ has no projective roots at infinity and has the finite affine zero set $S$ in the chart $X_0=1$. Let $H\in K[\mathbf U][X_0,\ldots,X_n]$ be homogeneous of degree two in the projective variables, with
--   $$
--   H(z)\ne0\ \text{in }K[\mathbf U]\quad\text{for every }z\in K^{n+1}\setminus\{0\}.
--   $$
--   Form the actual normalized resultant
--   $$
--   R(t,\mathbf U)=\operatorname{Res}(G_1(t),\ldots,G_n(t),H)\in K[\mathbf U][t].
--   $$
--   Then there are integral projective representatives $Q_x$ of $[1:x]$ for $x\in S$, each with a coordinate equal to one, positive multiplicities $\mu_x$, and $a\in K^\times$, such that
--   $$
--   \operatorname{TC}_t R=a\prod_{x\in S}H(\operatorname{res}(Q_x))^{\mu_x}.
--   $$
--
--   Every multiplicity is retained, and the representatives may specialize to points at infinity. This is a characteristic-free trailing-coefficient formula for the actual constructed resultant.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 5.2, equation (5.4) and its proof, printed pp. 21–22, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates the parameter trailing-coefficient identity for the actual resultant and a projectively nonvanishing quadratic auxiliary form. The generic product input is Andrews–Garg–Schost, arXiv:2602.17904, Theorem 4.3, printed p. 23, and Lemma 4.7, printed p. 25, https://arxiv.org/abs/2602.17904.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.polynomial_resultant_trailing_integral_product (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (σ : Type) (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
        (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
        (hG : ∀ i, (G i).IsHomogeneous (d i))
        (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) (hH : H.IsHomogeneous 2)
        (hAvoid : ∀ z : Fin (n+1) → K, z ≠ 0 →
          MvPolynomial.eval (fun j => MvPolynomial.C (z j)) H ≠ 0),
      let Gt : Fin n → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K) := fun i =>
        MvPolynomial.map (Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K)
          D.parameter.val) (G i)
      ∀ (hnoInf : ∀ z : Fin (n+1) → AlgebraicLaurentField K, z 0 = 0 →
          (∀ i, MvPolynomial.eval z (Gt i) = 0) → z = 0)
        (S : Finset (Fin n → AlgebraicLaurentField K))
        (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (Gt i) = 0}),
      ∃ (μ : (Fin n → AlgebraicLaurentField K) → ℕ)
        (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
        (a : K), a ≠ 0 ∧ (∀ x ∈ S, 0 < μ x) ∧
        (∀ x, ∃ j, Q x j = 1) ∧
        (∀ x, ∃ b : AlgebraicLaurentField K, b ≠ 0 ∧
          ∀ j, (Q x j).val = b * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) ∧
        (homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases (MvPolynomial.map
            (Polynomial.C : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K)) H)
            (fun i => MvPolynomial.map (Polynomial.mapRingHom
              (MvPolynomial.C : K →+* MvPolynomial σ K)) (G i)))).trailingCoeff = (MvPolynomial.C a : MvPolynomial σ K) * ∏ x ∈ S,
          (MvPolynomial.eval (fun j => MvPolynomial.C (D.residue (Q x j))) H) ^ μ x := by sorry
