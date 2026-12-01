-- Prove2me | Theorems.hex_87.hex_fe.Thm_APSCounting893_Main_parameterized_resultant_infinity_filter
-- name    : APSCounting893.Main.parameterized_resultant_infinity_filter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:38:03.955047+00:00
-- url     : https://prove2.me/theorems/87fee53d-f31d-5511-baf3-53c889be07db
-- title:
--   Actual resultant infinity filtering with positive multiplicities
-- statement:
--   Let $K$ be algebraically closed, and choose the specified valuation model on $E=\overline{K((t))}$. Let $G_1(t),\ldots,G_n(t)\in K[t][X_0,\ldots,X_n]$ be homogeneous forms of positive degrees whose actual generic projective zero set has no point at infinity and whose affine zero set is the finite set $S$.
--
--   For $\lambda\in K^n$, set
--   $$
--   H_{w,T}(X)=TX_0^2-X_0\sum_{j=1}^n\lambda_jX_j+\sum_{j=1}^n w^jX_j^2,
--   \qquad R(t,w,T)=\operatorname{Res}(G_1(t),\ldots,G_n(t),H_{w,T}).
--   $$
--   There are integral projective representatives $Q_x$ of $[1:x]$, each with a coordinate equal to one, positive multiplicities $\mu_x$, and $a\in K^\times$, such that
--   Write $S_{\mathrm{aff}}=\{x\in S:\operatorname{res}(Q_{x,0})\ne0\}$. Then
--   $$
--   \operatorname{TC}_w\operatorname{TC}_t R
--   =a\prod_{x\in S_{\mathrm{aff}}}
--   \left(T-\frac{\sum_{j=1}^n\lambda_j\operatorname{res}(Q_{x,j})}{\operatorname{res}(Q_{x,0})}\right)^{\mu_x}.
--
--   $$
--
--   Thus every projective specialization is retained until the $w$-extraction: those at infinity contribute a nonzero scalar, while affine specializations give the displayed linear factors with their full positive multiplicities. The formula holds in arbitrary characteristic.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 5.2, equation (5.4), and the proof of Theorem 5.3, printed pp. 21–22, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The parameter t here plays the role of the perturbation parameter epsilon in the first two trailing-coefficient extractions.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main MvPolynomial Classical

theorem APSCounting893.Main.parameterized_resultant_infinity_filter (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
        (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
        (hG : ∀ i, (G i).IsHomogeneous (d i)) (lam : Fin n → K),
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
        trailingCoefficient (0 : Fin 2)
          (homogeneousResultant (Fin.lastCases 2 d)
            (Fin.lastCases (MvPolynomial.map
              (Polynomial.C : MvPolynomial (Fin 2) K →+* Polynomial (MvPolynomial (Fin 2) K))
              (MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (0 : Fin (n+1)) ^ 2 -
              MvPolynomial.X 0 * (∑ j : Fin n, MvPolynomial.C (MvPolynomial.C (lam j)) * MvPolynomial.X j.succ) +
              ∑ j : Fin n, MvPolynomial.C (MvPolynomial.X (0 : Fin 2) ^ (j.val+1)) * MvPolynomial.X j.succ ^ 2))
              (fun i => MvPolynomial.map (Polynomial.mapRingHom
                (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)) (G i)))).trailingCoeff =
        (C a : MvPolynomial (Fin 2) K) *
          ∏ x ∈ S.filter (fun x => D.residue (Q x 0) ≠ 0),
            (X 1 - C ((∑ j : Fin n, lam j * D.residue (Q x j.succ)) /
              D.residue (Q x 0))) ^ μ x := by sorry
