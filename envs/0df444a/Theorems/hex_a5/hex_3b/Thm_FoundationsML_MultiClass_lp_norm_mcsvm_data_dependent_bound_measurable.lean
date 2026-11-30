-- Prove2me | Theorems.hex_a5.hex_3b.Thm_FoundationsML_MultiClass_lp_norm_mcsvm_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.lp_norm_mcsvm_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:23.638524+00:00
-- url     : https://prove2.me/theorems/a53b3195-63ba-55d8-881c-e8948b5f2b21
-- title:
--   Corollary 3 ($p\ge2$): $A_p\le\frac{2\Lambda\sqrt\pi}{n}[\sum_i\|x_i\|_2^2]^{1/2}(L_1c^{1-1/p}+L_2c^{1/2-1/p})$ w.p. $1-\delta$ (measurable suprema)
-- statement:
--   This is Corollary 3 of Lei, Dogan, Zhou and Kloft for $p\ge2$: the probabilistic data-dependent generalization bound for $\ell_p$-norm regularized multi-class predictors. It is stated under explicit measurability hypotheses on the suprema, and for $p\ge2$ it is slightly stronger than the printed bound.
--
--   Let $d,c\ge1$, $n\ge1$, $p\ge2$, $\Lambda\ge0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$ with i.i.d. sample $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. The hypothesis space is
--   $$
--   H_{p,\Lambda}=\Big\{h_w(x)=(\langle w_j,x\rangle)_{j=1}^c:\ \|w\|_{2,p}=\Big(\sum_{j=1}^c\|w_j\|_2^p\Big)^{1/p}\le\Lambda\Big\}.
--   $$
--   Let $\Psi_y:\mathbb R^c\to\mathbb R$ be losses that are Lipschitz with respect to the paper's variant of the $\ell_2$-norm with constants $L_1,L_2\ge0$, i.e. $|\Psi_y(u)-\Psi_y(v)|\le L_1\|u-v\|_2+L_2|u_y-v_y|$. Assume:
--
--   1. every loss $(x,y)\mapsto\Psi_y(h(x))$, $h\in H_{p,\Lambda}$, is measurable with values in $[0,B_\Psi]$, $B_\Psi>0$;
--   2. the suprema over $H_{p,\Lambda}$ of the empirical deviation, the ghost-sample difference and the Rademacher sums of the losses are measurable in the samples.
--
--   Then for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_{i=1}^n\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{2\Lambda\sqrt\pi}{n}\Big[\sum_{i=1}^n\|x_i\|_2^2\Big]^{1/2}\Big(L_1c^{1-\frac1p}+L_2c^{\frac12-\frac1p}\Big).
--   $$
--   The left-hand side, maximized over $h$, is $A_p$ in eq. (15) of the paper (with $K(x,x)=\|x\|_2^2$). For $p\ge2$ the printed right-hand side of (15) at $q=p$ carries an additional factor $(p^*)^{1/2}\ge1$, so the displayed bound implies (15) for linear kernels.
--
--   **Formalization Note** The feature map is the identity on $\mathbb R^d$ (`EuclideanSpace ℝ (Fin d)`), and the labels are `Fin c`. The measurability hypotheses replace the paper's implicit assumption that suprema over the hypothesis class are random variables. They are inherited from the platform theorem `gaussian_complexity_data_dependent_bound_measurable` (Theorem 2).
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.3, Corollary 3, eq. (15), p. 11 (case p >= 2, linear kernel); proof in Section 6.1 (Proof of Corollary 3), p. 26, via Theorem 2 / eq. (37), p. 25

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem lp_norm_mcsvm_data_dependent_bound_measurable {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 2 ≤ p) (hΛ : 0 ≤ Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ ∧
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
          (L1 * (c : ℝ) ^ (1 - 1 / p) + L2 * (c : ℝ) ^ (1 / 2 - 1 / p))}).toReal := by sorry

end FoundationsML.MultiClass
