-- Prove2me | Theorems.hex_84.hex_aa.Thm_FoundationsML_MultiClass_crammer_singer_gaussian_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.crammer_singer_gaussian_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:43:52.660275+00:00
-- url     : https://prove2.me/theorems/84aa517e-c502-5148-bb8b-638f58b21901
-- title:
--   Corollary 11 (a): the Crammer–Singer MC-SVM, $A_2\le\frac{2\Lambda\sqrt\pi}{n}[\sum_i\|x_i\|_2^2]^{1/2}\cdot 2L_\ell\sqrt c$ (measurable suprema)
-- statement:
--   This is part (a) of Corollary 11 of Lei, Dogan, Zhou and Kloft, the Gaussian-complexity generalization bound for the Crammer–Singer MC-SVM with the Frobenius ($\ell_{2,2}$) regularizer. It is stated under explicit measurability hypotheses on the suprema, and its constant is smaller than the printed one by a factor $\sqrt2$.
--
--   Let $\ell:\mathbb R\to\mathbb R$ be non-increasing and $L_\ell$-Lipschitz, $L_\ell\ge0$, and let $c\ge2$. The loss (eq. (23)) is
--   $$
--   \Psi^\ell_y(t)=\max_{y'\ne y}\ell(t_y-t_{y'}),\qquad t\in\mathbb R^c .
--   $$
--   Let $n\ge1$, $\Lambda\ge0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$ with i.i.d. sample $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. The hypothesis space is
--   $$
--   H_{\Lambda}=\Big\{h_w(x)=(\langle w_j,x\rangle)_{j=1}^c:\ \|w\|_{2,2}=\Big(\sum_{j=1}^c\|w_j\|_2^2\Big)^{1/2}\le\Lambda\Big\}.
--   $$
--   Assume:
--
--   1. every loss $(x,y)\mapsto\Psi_y(h(x))$, $h\in H_\Lambda$, is measurable with values in $[0,B_\Psi]$, $B_\Psi>0$;
--   2. the suprema over $H_\Lambda$ of the empirical deviation, the ghost-sample difference and the Rademacher sums of the losses are measurable in the samples.
--
--   Then for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_\Lambda$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_{i=1}^n\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{2\Lambda\sqrt\pi}{n}\Big[\sum_{i=1}^n\|x_i\|_2^2\Big]^{1/2}\cdot 2L_\ell\sqrt c .
--   $$
--   The left-hand side, maximized over $h$, is $A_2$ of the paper (with $K(x,x)=\|x\|_2^2$), whose printed bound is $\frac{4L_\ell\Lambda\sqrt{2\pi c}}{n}[\sum_iK(x_i,x_i)]^{1/2}$.
--
--   **Formalization Note** The feature map is the identity on $\mathbb R^d$ (`EuclideanSpace ℝ (Fin d)`), and the labels are `Fin c`. The loss is defined on all of $\mathbb R^c$. The measurability hypotheses are those of the platform theorem `lp_norm_mcsvm_data_dependent_bound_measurable` (Corollary 3) at $p=2$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.1, Corollary 11 (a), p. 15, from Example 1 (eq. (23)), p. 14, and Corollary 3, eq. (15), p. 11 (p = 2)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem crammer_singer_gaussian_data_dependent_bound_measurable {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (hne : ∀ y : Fin c, (univ.erase y).Nonempty)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => (univ.erase y).sup' (hne y) (fun j => ℓ (t y - t j))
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
          (2 * Lℓ * Real.sqrt c)}).toReal := by sorry

end FoundationsML.MultiClass
