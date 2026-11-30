-- Prove2me | Theorems.hex_73.hex_74.Thm_FoundationsML_MultiClass_top_k_svm_gaussian_complexity_finite_subclass
-- name    : FoundationsML.MultiClass.top_k_svm_gaussian_complexity_finite_subclass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:17:50.097222+00:00
-- url     : https://prove2.me/theorems/73747667-90e2-54a2-bd1c-3b9922467d96
-- title:
--   Gaussian complexity of the top-$k$ MC-SVM loss class: $\sqrt2\Lambda(c^{1/p^*}k^{-1/2}+c^{1/2-1/p})(\sum_i\|x_i\|^2)^{1/2}$, $p\ge2$
-- statement:
--   This is the Gaussian-complexity estimate behind the generalization bound of Lei, Dogan, Zhou and Kloft for the top-$k$ multi-class SVM (Corollary 16 (a)). It is stated for finite subfamilies of the hypothesis class, and for $\ell_{2,p}$ constraints with $p\ge2$; the paper treats $p=2$.
--
--   Let $x_1,\dots,x_n\in\mathbb R^d$ be feature vectors with labels $y_1,\dots,y_n\in\{1,\dots,c\}$, let $1\le k\le c$, $p\ge2$, and $\Lambda\ge0$. Let $\{W_t:t\in T\}$ be a finite nonempty family of linear hypotheses $W_t=(W_{t,1},\dots,W_{t,c})$, $W_{t,j}\in\mathbb R^d$, with
--   $$
--   \|W_t\|_{2,p}=\Big(\sum_{j=1}^c\|W_{t,j}\|_2^p\Big)^{1/p}\le\Lambda .
--   $$
--   The score vector of $W_t$ at $x$ is $(\langle W_{t,j},x\rangle)_{j\le c}$. Let $\Psi^k_y$ be the top-$k$ hinge loss
--   $$
--   \Psi^k_y(s)=\max\Big\{0,\ \frac1k\max_{|A|=k}\sum_{j\in A}\big(\mathbb 1_{y\ne j}+s_j-s_y\big)\Big\},
--   $$
--   and let $g_1,\dots,g_n$ be independent standard Gaussian variables. With $p^*=p/(p-1)$,
--   $$
--   \mathbb E\max_{t\in T}\sum_{i=1}^ng_i\,\Psi^k_{y_i}\big((\langle W_{t,j},x_i\rangle)_j\big)\ \le\ \sqrt2\,\Lambda\Big(\frac{c^{1/p^*}}{\sqrt k}+c^{1/2-1/p}\Big)\Big(\sum_{i=1}^n\|x_i\|_2^2\Big)^{1/2}.
--   $$
--
--   For $p=2$ the factor is $\sqrt{c/k}+1$, the factor $(c^{1/2}k^{-1/2}+1)$ of Corollary 16 (a). Choosing $k$ proportional to $c$ thus gives a Gaussian complexity independent of the number of classes. With a kernel, $\|x_i\|_2^2=K(x_i,x_i)$.
--
--   **Formalization Note** The Gaussian variables are coordinates of a standard Gaussian vector indexed by $\{1..n\}\sqcup(\{1..n\}\times\{1..c\})$; only the $g_i$ appear in the statement, matching the platform's structural lemma `gaussian_complexity_multiclass_structural_lemma`. The maximum over $T$ is `Finset.sup'`, and the exponent $1/p^*$ is written $1-1/p$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.2, Corollary 16 (a), p. 16 (Gaussian-complexity part, here for l_{2,p} constraints with p >= 2; p = 2 is the paper's case), via Lemma 1, Example 6 and eqs. (40)-(41) of Section 6.1

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem top_k_svm_gaussian_complexity_finite_subclass {T : Type} [Fintype T] [Nonempty T] {n c d k : ℕ} (hk : 1 ≤ k) (hkc : k ≤ c)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → Fin c)
    (W : T → Fin c → EuclideanSpace ℝ (Fin d)) (p Λ : ℝ) (hp : 2 ≤ p) (hΛ : 0 ≤ Λ)
    (hW : ∀ t, (∑ j, ‖W t j‖ ^ p) ^ (1 / p) ≤ Λ) :
    let hS : (univ.powersetCard k : Finset (Finset (Fin c))).Nonempty :=
      powersetCard_nonempty.2 (by simpa using hkc)
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => max 0 ((1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y)))
    ∫ ω, univ.sup' univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * Ψ (y i) (fun j => inner ℝ (W t j) (x i)))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤
      Real.sqrt 2 * Λ * ((c : ℝ) ^ (1 - 1 / p) / Real.sqrt k + (c : ℝ) ^ (1 / 2 - 1 / p)) *
        Real.sqrt (∑ i, ‖x i‖ ^ 2) := by sorry

end FoundationsML.MultiClass
