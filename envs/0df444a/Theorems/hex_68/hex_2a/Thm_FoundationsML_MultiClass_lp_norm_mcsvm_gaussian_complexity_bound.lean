-- Prove2me | Theorems.hex_68.hex_2a.Thm_FoundationsML_MultiClass_lp_norm_mcsvm_gaussian_complexity_bound
-- name    : FoundationsML.MultiClass.lp_norm_mcsvm_gaussian_complexity_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:17:06.534245+00:00
-- url     : https://prove2.me/theorems/682a4415-96be-5e9a-a7be-d92e4e9f3edf
-- title:
--   Gaussian complexity of $\ell_{2,p}$-constrained multi-class loss classes for $(L_1,L_2)$-Lipschitz losses: $\sqrt2\Lambda(L_1c^{1/p^*}+L_2c^{1/2-1/p})(\sum_i\|x_i\|^2)^{1/2}$
-- statement:
--   This is the Gaussian-complexity estimate behind Corollary 3 of Lei, Dogan, Zhou and Kloft (data-dependent bound for $\ell_p$-norm regularized multi-class classifiers with losses Lipschitz with respect to the variant of the $\ell_2$-norm), in the regime $p\ge2$ with $q=p$. It is stated for finite subfamilies of the hypothesis class.
--
--   Let $x_1,\dots,x_n\in\mathbb R^d$ be feature vectors, $c\ge1$ the number of classes, $r(1),\dots,r(n)\in\{1,\dots,c\}$ indices (labels), $p\ge2$, and $\Lambda\ge0$. Let $f_1,\dots,f_n:\mathbb R^c\to\mathbb R$ satisfy, for some $L_1,L_2\ge0$,
--   $$
--   |f_i(u)-f_i(u')|\le L_1\|u-u'\|_2+L_2|u_{r(i)}-u'_{r(i)}|\qquad(u,u'\in\mathbb R^c).
--   $$
--   Let $\{W_t:t\in T\}$ be a finite nonempty family of linear hypotheses $W_t=(W_{t,1},\dots,W_{t,c})$, $W_{t,j}\in\mathbb R^d$, with $\|W_t\|_{2,p}=(\sum_j\|W_{t,j}\|_2^p)^{1/p}\le\Lambda$. Let $g_1,\dots,g_n$ be independent standard Gaussian variables and $p^*=p/(p-1)$. Then
--   $$
--   \mathbb E\max_{t\in T}\sum_{i=1}^ng_i\,f_i\big((\langle W_{t,j},x_i\rangle)_{j\le c}\big)\ \le\ \sqrt2\,\Lambda\Big(L_1c^{1/p^*}+L_2c^{1/2-1/p}\Big)\Big(\sum_{i=1}^n\|x_i\|_2^2\Big)^{1/2}.
--   $$
--
--   In the paper, $f_i=\Psi_{y_i}$ is the loss at the $i$-th example and $\|x_i\|_2^2=K(x_i,x_i)$. The bracket corresponds to $L_1(q^*)^{1/2}c^{1/q^*}+L_2(q^*)^{1/2}\max(c^{1/q^*-1/2},1)$ in (15) at $q=p$, without the factors $(q^*)^{1/2}$, which are not needed when $q^*\le2$. Multiplying by $2\sqrt\pi/n$ and adding the concentration term gives the generalization bound. Taking $L_2$ large relative to $L_1$ is what yields milder class-size dependence than the classical structural result.
--
--   **Formalization Note** The Gaussian variables are coordinates of a standard Gaussian vector indexed by $\{1..n\}\sqcup(\{1..n\}\times\{1..c\})$, as in the platform's structural lemma `gaussian_complexity_multiclass_structural_lemma`, which the proof uses. The maximum over $T$ is `Finset.sup'`.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.3, Corollary 3 (eq. (15)), p. 11, Gaussian-complexity part for p >= 2 and q = p; proof in Section 6.1 (eqs. (40)-(41)), pp. 26-27

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem lp_norm_mcsvm_gaussian_complexity_bound {T : Type} [Fintype T] [Nonempty T] {n c d : ℕ} (hc : 1 ≤ c)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → Fin c)
    (f : Fin n → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hf : ∀ i u v, |f i u - f i v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u (r i) - v (r i)|)
    (W : T → Fin c → EuclideanSpace ℝ (Fin d)) (p Λ : ℝ) (hp : 2 ≤ p) (hΛ : 0 ≤ Λ)
    (hW : ∀ t, (∑ j, ‖W t j‖ ^ p) ^ (1 / p) ≤ Λ) :
    ∫ ω, univ.sup' univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * f i (fun j => inner ℝ (W t j) (x i)))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤
      Real.sqrt 2 * Λ * (L1 * (c : ℝ) ^ (1 - 1 / p) + L2 * (c : ℝ) ^ (1 / 2 - 1 / p)) *
        Real.sqrt (∑ i, ‖x i‖ ^ 2) := by sorry

end FoundationsML.MultiClass
