-- Prove2me | Theorems.hex_a7.hex_9d.Thm_FoundationsML_MultiClass_top_k_mcsvm_gaussian_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.top_k_mcsvm_gaussian_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:38:30.149705+00:00
-- url     : https://prove2.me/theorems/a79de113-4457-5a0a-9c1f-0764f11e6eb4
-- title:
--   Corollary 16 (a): top-$k$ MC-SVM, $A_2\le\frac{2\Lambda\sqrt\pi}{n}(c^{1/2}k^{-1/2}+1)[\sum_i\|x_i\|_2^2]^{1/2}$ (measurable suprema)
-- statement:
--   This is part (a) of Corollary 16 of Lei, Dogan, Zhou and Kloft: the Gaussian-complexity generalization bound for the top-$k$ MC-SVM with the Frobenius ($\ell_{2,2}$) regularizer. It is stated under explicit measurability hypotheses on the suprema, and its constant is smaller than the printed one by a factor $\sqrt2$.
--
--   Let $n,c\ge1$, $1\le k\le c$, $\Lambda\ge0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$ with i.i.d. sample $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. The top-$k$ hinge loss (eq. (28)) is
--   $$
--   \Psi^k_y(t)=\max\Big\{0,\ \frac1k\sum_{j=1}^k\big(\mathbb 1_{y\ne1}+t_1-t_y,\dots,\mathbb 1_{y\ne c}+t_c-t_y\big)_{[j]}\Big\},\qquad t\in\mathbb R^c ,
--   $$
--   where $v_{[j]}$ is the $j$-th largest entry of $v$; equivalently, the inner average is the maximum over $k$-element subsets $A\subseteq\{1,\dots,c\}$ of $\frac1k\sum_{j\in A}(\mathbb 1_{y\ne j}+t_j-t_y)$. The hypothesis space is
--   $$
--   H_{\Lambda}=\Big\{h_w(x)=(\langle w_j,x\rangle)_{j=1}^c:\ \|w\|_{2,2}=\Big(\sum_{j=1}^c\|w_j\|_2^2\Big)^{1/2}\le\Lambda\Big\}.
--   $$
--   Assume:
--
--   1. every loss $(x,y)\mapsto\Psi^k_y(h(x))$, $h\in H_\Lambda$, is measurable with values in $[0,B_\Psi]$, $B_\Psi>0$;
--   2. the suprema over $H_\Lambda$ of the empirical deviation, the ghost-sample difference and the Rademacher sums of the losses are measurable in the samples.
--
--   Then for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_\Lambda$ satisfies
--   $$
--   \mathbb E\Psi^k_y(h(x))-\frac1n\sum_{i=1}^n\Psi^k_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{2\Lambda\sqrt\pi}{n}\Big(\frac{\sqrt c}{\sqrt k}+1\Big)\Big[\sum_{i=1}^n\|x_i\|_2^2\Big]^{1/2}.
--   $$
--   The left-hand side, maximized over $h$, is $A_2$ of the paper (with $K(x,x)=\|x\|_2^2$), whose printed bound is $\frac{2\Lambda\sqrt{2\pi}}{n}(c^{1/2}k^{-1/2}+1)[\sum_iK(x_i,x_i)]^{1/2}$. The factor $k^{-1/2}$ shows that the bound improves as $k$ grows, and does not depend on $c$ once $k$ is proportional to $c$.
--
--   **Formalization Note** The feature map is the identity on $\mathbb R^d$ (`EuclideanSpace ℝ (Fin d)`), and the labels are `Fin c`. The sorted top-$k$ sum is written as `Finset.sup'` over `powersetCard k`. The measurability hypotheses are those of the platform theorem `lp_norm_mcsvm_data_dependent_bound_measurable` (Corollary 3) at $p=2$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.2, Corollary 16 (a), p. 16, with the loss (28) and Example 6, p. 15; via Corollary 3, eq. (15), p. 11 (p = 2)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem top_k_mcsvm_gaussian_data_dependent_bound_measurable {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let hS : (univ.powersetCard k : Finset (Finset (Fin c))).Nonempty :=
      powersetCard_nonempty.2 (by simpa using hkc)
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => max 0 ((1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y)))
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    (∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (Real.sqrt c / Real.sqrt k + 1)}).toReal := by sorry

end FoundationsML.MultiClass
