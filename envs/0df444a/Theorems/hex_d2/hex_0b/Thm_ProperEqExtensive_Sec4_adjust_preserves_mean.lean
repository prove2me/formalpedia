-- Prove2me | Theorems.hex_d2.hex_0b.Thm_ProperEqExtensive_Sec4_adjust_preserves_mean
-- name    : ProperEqExtensive.Sec4.adjust_preserves_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:18.475725+00:00
-- url     : https://prove2.me/theorems/d20be742-e779-5641-8a35-7d0816ccbe2a
-- title:
--   Affine-dependency adjustments preserve the expectation $x^*$ (proof of Theorem 4.2)
-- statement:
--   Let $E$ be a real vector space, and let $V\subseteq E$ be a finite set of vertices with finite subsets $T,B\subseteq V$. Suppose every $s\in T$ is an affine combination of $B$:
--
--   $$s=\sum_{b\in B}c(s,b)\,b,\qquad\sum_{b\in B}c(s,b)=1 .$$
--
--   For any weights $\lambda:V\to\mathbb R$ and any coefficients $\alpha:T\to\mathbb R$, define the adjusted weights
--
--   $$\lambda^*=\lambda+\sum_{s\in T}\alpha(s)\Bigl(\mathbf 1(s)-\sum_{b\in B}c(s,b)\,\mathbf 1(b)\Bigr).$$
--
--   Then $\lambda^*$ has the same mean and the same total mass as $\lambda$:
--
--   $$\sum_{v\in V}\lambda^*(v)\,v=\sum_{v\in V}\lambda(v)\,v,\qquad\sum_{v\in V}\lambda^*(v)=\sum_{v\in V}\lambda(v).$$
--
--   This is the claim "by the previous Lemma 4.4, $\mathbb E_{x\sim\lambda^*}x=\mathbb E_{x\sim\lambda}x=x^*$" in the proof of Theorem 4.2. Lemma 4.4 writes each vertex $s$ as an affine combination of the anchors $B_s=\{s_\sigma\}$, so shifting mass along such a combination leaves the expectation $x^*$ and the total probability unchanged, whatever the $\alpha(s)$ are.
--
--   **Formalization Note** The indicator $\mathbf 1(b)$ for $b\in B$ is encoded as `if v ∈ B then c s v else 0`; the coefficients $c(s,\cdot)$ are given on all of $E$ and only their values on $B$ matter.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 4.2, definition of λ* and the claim E_{λ*} x = E_λ x = x* via Lemma 4.4, p. 12 (PDF p. 14).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem adjust_preserves_mean {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (V T B : Finset E) (hT : T ⊆ V) (hB : B ⊆ V) (c : E → E → ℝ)
    (hcomb : ∀ s ∈ T, s = ∑ b ∈ B, c s b • b) (hsum : ∀ s ∈ T, ∑ b ∈ B, c s b = 1)
    (lam α : E → ℝ) :
    ∑ v ∈ V, (lam v + ∑ s ∈ T, α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0)) • v =
        ∑ v ∈ V, lam v • v ∧
      ∑ v ∈ V, (lam v + ∑ s ∈ T, α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0)) =
        ∑ v ∈ V, lam v := by sorry

end ProperEqExtensive.Sec4
