-- Prove2me | Theorems.hex_9c.hex_a5.Thm_FoundationsML_MultiClass_neural_network_margin_bound_adaptive_weights_odd_sigmoid
-- name    : FoundationsML.MultiClass.neural_network_margin_bound_adaptive_weights_odd_sigmoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:48.219167+00:00
-- url     : https://prove2.me/theorems/9ca56a42-cc76-558b-ab22-5bf33bfabce3
-- title:
--   Adaptive neural network margin bound for odd sigmoids: $\Lambda(f)=\prod_k(4L_kW_k(f)+1)$, probability $\le 2e^{-2t^2}/(3-2\zeta(\alpha))$ (KP Thm 14)
-- statement:
--   This is Theorem 14 of Koltchinskii and Panchenko, with the printed constant $4L_kW_k(f)$, for odd sigmoids such as $\tanh$: a margin bound for neural networks that holds simultaneously for all depths and all sizes of the weights. The penalty is computed from the network actually chosen, through the $\ell_1$-norms of its neurons' weight vectors.
--
--   Let $\mathcal H=\{h_j:j\in\iota\}$ be a countable, nonempty, uniformly bounded family of measurable base functions $S\to\mathbb R$. For $j\ge1$ let $\sigma_j:\mathbb R\to\mathbb R$ be $L_j$-Lipschitz and odd, $\sigma_j(-u)=-\sigma_j(u)$. For a weight profile $A=(A_j)_{j\ge1}$ let $\mathcal H_l(A)$ be the class of $l$-layer networks of Theorem 13:
--   $$
--   \mathcal H_0(A)=\mathcal H,\qquad \mathcal H_j(A)=\Big\{\sigma_j\Big(\sum_{i=1}^mw_ih_i\Big):\ h_i\in\mathcal H_{j-1}(A),\ \|w\|_{\ell_1}\le A_j\Big\}\cup\mathcal H_{j-1}(A).
--   $$
--   Every network $f$ in a family $\mathcal N$ has a depth $\ell(f)$ and layer weights $W_k(f)>0$, $1\le k\le\ell(f)$. Here $W_k(f)$ is the largest $\ell_1$-norm of the weight vector of a neuron in layer $k$, or a floor $b_k>0$ if that is larger. The function computed by $f$ lies in $\mathcal H_{\ell(f)}(A)$ whenever $W_k(f)\le A_k$ for all $k\le\ell(f)$. Put
--   $$
--   \Lambda(f)=\prod_{k=1}^{\ell(f)}\big(4L_kW_k(f)+1\big),\qquad \Gamma_\alpha(f)=\sum_{k=1}^{\ell(f)}\sqrt{\frac\alpha2\log\big(2+|\log_2W_k(f)|\big)} .
--   $$
--   Labelled examples $Z_i=(X_i,Y_i)\in S\times\{-1,1\}$ are i.i.d. with law $P$, $P_n$ is their empirical measure, and $\tilde f(x,y)=yf(x)$. Let $G_n(\mathcal H)=\mathbb E\,\mathbb E_g\sup_{h\in\mathcal H}|n^{-1}\sum_ig_ih(X_i)|$ be the Gaussian complexity of the base class. Let $\varphi$ be non-increasing, $L$-Lipschitz, with $\varphi\ge I_{(-\infty,0]}$. Let $\alpha>1$ satisfy $\zeta(\alpha)<3/2$. Then for all $n\ge1$ and $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathcal N:\ P\{\tilde f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\varphi\big(\tilde f/\delta\big)+\frac{2\sqrt{2\pi}L}{\delta}\Lambda(f)\,G_n(\mathcal H)+\Big(\frac{\log\log_2(2\delta^{-1})}{n}\Big)^{1/2}\Big]+\frac{\Gamma_\alpha(f)+t+2}{\sqrt n}\Big\}\le\frac{2}{3-2\zeta(\alpha)}e^{-2t^2}.
--   $$
--
--   Because the bound holds uniformly over $\mathcal N$, it applies to a network $f_S$ chosen from the data. It justifies penalizing training error by $\Lambda(f)G_n(\mathcal H)/\delta$ plus the small term $\Gamma_\alpha(f)/\sqrt n$, which is the starting point of the complexity-penalization method of Theorem 15.
--
--   **Formalization Note** Networks are an abstract type $N$ with an evaluation map, a depth and layer weights. The only property used is the one in the statement: bounding the layer weights by $A$ puts the computed function in $\mathcal H_{\ell(f)}(A)$. Oddness replaces the paper's range condition and gives the factor $L_jA_j+1$ of the Remark after Theorem 13. With that factor, the printed $4L_kW_k(f)$ dominates $L_k2^{k_j}$ on every shell of the proof, including $\Delta_1=[1/2,2)$. $\zeta(\alpha)$ is written as $\sum_{k\ge0}(k+1)^{-\alpha}$. The infimum runs over $(0,1]$ rather than the printed $(0,1)$, which only enlarges the event. The probability is the outer probability.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 6, Theorem 14 and its proof (shells Delta_k, union bound with Theorem 13), pp. 30-32 (arXiv version), for odd sigma_j as in the Remark after Theorem 13; printed constant 4L_kW_k

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem neural_network_margin_bound_adaptive_weights_odd_sigmoid {S ι N : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (σ : ℕ → ℝ → ℝ) (Lσ : ℕ → ℝ) (hLσ : ∀ j, 0 ≤ Lσ j)
    (hodd : ∀ j u, σ j (-u) = -σ j u) (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lσ j * |u - v|)
    (Hf : (ℕ → ℝ) → ℕ → Set (S → ℝ)) (hHf0 : ∀ A, Hf A 0 = Set.range H)
    (hHf : ∀ A j, Hf A (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        ∑ i, |w i| ≤ A (j + 1) ∧ (∀ i, h i ∈ Hf A j) ∧
          f = fun x => σ (j + 1) (∑ i, w i * h i x)} ∪ Hf A j)
    (net : N → S → ℝ) (depth : N → ℕ) (W : N → ℕ → ℝ) (hW : ∀ f j, 0 < W f j)
    (hnet : ∀ (f : N) (A : ℕ → ℝ), (∀ j, 0 ≤ A j) →
      (∀ j ∈ Finset.Icc 1 (depth f), W f j ≤ A j) → net f ∈ Hf A (depth f))
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (α : ℝ) (hα : 1 < α) (hζ : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) < 3 / 2)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Gn : ℝ := ∫ Z, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    let Λ : N → ℝ := fun f => ∏ j ∈ range (depth f), (4 * Lσ (j + 1) * W f (j + 1) + 1)
    let Γ : N → ℝ := fun f => ∑ j ∈ range (depth f),
      Real.sqrt (α / 2 * Real.log (2 + |Real.logb 2 (W f (j + 1))|))
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f : N,
        (P {z | (if z.2 then (1 : ℝ) else -1) * net f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) +
          2 * Real.sqrt (2 * Real.pi) * L / δ * Λ f * Gn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (Γ f + t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * (3 - 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α))⁻¹ * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
