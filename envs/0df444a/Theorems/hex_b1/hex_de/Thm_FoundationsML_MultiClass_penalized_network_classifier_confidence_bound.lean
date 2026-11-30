-- Prove2me | Theorems.hex_b1.hex_de.Thm_FoundationsML_MultiClass_penalized_network_classifier_confidence_bound
-- name    : FoundationsML.MultiClass.penalized_network_classifier_confidence_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:50:57.068677+00:00
-- url     : https://prove2.me/theorems/b1de42f7-0f6e-5e86-86c9-ddf8ad9162e7
-- title:
--   Penalized neural network classifier: $P\{\tilde f_S\le0\}\le\inf_f[P_n\{\tilde f\le0\}+\inf_\delta\hat\pi_n(f;\delta)]+\frac{t+2}{\sqrt n}$ w.p. $\ge1-\frac{2e^{-2t^2}}{3-2\zeta(\alpha)}$ (KP Thm 15)
-- statement:
--   This is the first bound of Theorem 15 of Koltchinskii and Panchenko: an upper confidence bound on the generalization error of a neural network chosen by minimizing a penalized training error.
--
--   The setting is that of Theorem 14. $\mathcal H=\{h_j:j\in\iota\}$ is a countable, nonempty, uniformly bounded family of measurable base functions. The sigmoids $\sigma_j$ are $L_j$-Lipschitz with $\sigma_j(0)=0$. $\mathcal H_l(A)$ are the network classes with layer weight bounds $A$. Every network $f$ in a family $\mathcal N$ has depth $\ell(f)$ and layer weights $W_k(f)>0$, and the function it computes lies in $\mathcal H_{\ell(f)}(A)$ whenever $W_k(f)\le A_k$ for $k\le\ell(f)$. As there,
--   $$
--   \Lambda(f)=\prod_{k=1}^{\ell(f)}\big(8L_kW_k(f)+1\big),\qquad \Gamma_\alpha(f)=\sum_{k=1}^{\ell(f)}\sqrt{\frac\alpha2\log\big(2+|\log_2W_k(f)|\big)},
--   $$
--   with $\alpha>1$ and $\zeta(\alpha)<3/2$, and $G_n(\mathcal H)$ is the Gaussian complexity of the base class. For a sample $S=(Z_1,\dots,Z_n)$, $Z_i=(X_i,Y_i)$ i.i.d. with law $P$, define the data-dependent penalty
--   $$
--   \hat\pi_n(f;\delta)=P_n\{0<\tilde f\le\delta\}+\frac{2\sqrt{2\pi}}{\delta}\Lambda(f)G_n(\mathcal H)+\Big(\frac{\log\log_2(2\delta^{-1})}{n}\Big)^{1/2}+\frac{\Gamma_\alpha(f)}{\sqrt n},
--   $$
--   where $\tilde f(x,y)=yf(x)$. Let $\mathcal F\subseteq\mathcal N$ and let $f_S\in\mathcal F$ minimize the penalized training error
--   $$
--   P_n\{\tilde f\le0\}+\inf_{\delta\in(0,1]}\hat\pi_n(f;\delta)
--   $$
--   over $f\in\mathcal F$, for every sample. Then for all $n\ge1$ and $t>0$,
--   $$
--   \mathbb P\Big\{P\{\tilde f_S\le0\}>\inf_{f\in\mathcal F}\Big[P_n\{\tilde f\le0\}+\inf_{\delta\in(0,1]}\hat\pi_n(f;\delta)\Big]+\frac{t+2}{\sqrt n}\Big\}\le\frac{2}{3-2\zeta(\alpha)}e^{-2t^2}.
--   $$
--
--   Thus the minimal value of the penalized criterion, which is computable from the data and the base class, is an upper confidence bound for the true error of the selected network.
--
--   **Formalization Note** The selection $f_S$ is any map from samples to $\mathcal F$ that minimizes the criterion; no measurability is assumed, and the probability is the outer probability. Networks are an abstract type, as in the platform theorem `neural_network_margin_bound_adaptive_weights`, which also explains the constant $8L_kW_k$ in place of the printed $4L_kW_k$. The empirical frequencies are written as counts divided by $n$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 6, definition of f_S and pi_n-hat before Theorem 15, Theorem 15 first bound and its proof (from Theorem 14), pp. 32-33 (arXiv version); constant 8L_kW_k as in the corrected Theorem 14

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem penalized_network_classifier_confidence_bound {S ι N : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (σ : ℕ → ℝ → ℝ) (Lσ : ℕ → ℝ) (hLσ : ∀ j, 0 ≤ Lσ j)
    (hσ0 : ∀ j, σ j 0 = 0) (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lσ j * |u - v|)
    (Hf : (ℕ → ℝ) → ℕ → Set (S → ℝ)) (hHf0 : ∀ A, Hf A 0 = Set.range H)
    (hHf : ∀ A j, Hf A (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        ∑ i, |w i| ≤ A (j + 1) ∧ (∀ i, h i ∈ Hf A j) ∧
          f = fun x => σ (j + 1) (∑ i, w i * h i x)} ∪ Hf A j)
    (net : N → S → ℝ) (depth : N → ℕ) (W : N → ℕ → ℝ) (hW : ∀ f j, 0 < W f j)
    (hnet : ∀ (f : N) (A : ℕ → ℝ), (∀ j, 0 ≤ A j) →
      (∀ j ∈ Finset.Icc 1 (depth f), W f j ≤ A j) → net f ∈ Hf A (depth f))
    (α : ℝ) (hα : 1 < α) (hζ : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) < 3 / 2)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t)
    (F : Set N) (fS : (Fin n → S × Bool) → N) (hfS : ∀ Z, fS Z ∈ F) :
    let Gn : ℝ := ∫ Z, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    let Λ : N → ℝ := fun f => ∏ j ∈ range (depth f), (8 * Lσ (j + 1) * W f (j + 1) + 1)
    let Γ : N → ℝ := fun f => ∑ j ∈ range (depth f),
      Real.sqrt (α / 2 * Real.log (2 + |Real.logb 2 (W f (j + 1))|))
    let crit : (Fin n → S × Bool) → N → ℝ := fun Z f =>
      (1 / (n : ℝ)) * ((univ.filter fun i : Fin n => (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ 0).card : ℝ) +
      ⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ((univ.filter fun i : Fin n =>
          0 < (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ∧ (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ δ).card : ℝ) +
        2 * Real.sqrt (2 * Real.pi) / δ * Λ f * Gn +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n) + Γ f / Real.sqrt n)
    (∀ Z, ∀ f ∈ F, crit Z (fS Z) ≤ crit Z f) →
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool |
        (P {z | (if z.2 then (1 : ℝ) else -1) * net (fS Z) z.1 ≤ 0}).toReal >
        (⨅ f : F, crit Z f) + (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * (3 - 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α))⁻¹ * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
