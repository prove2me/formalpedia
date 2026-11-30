-- Prove2me | Theorems.hex_cc.hex_20.Thm_FoundationsML_MultiClass_neural_network_margin_bound_odd_sigmoid
-- name    : FoundationsML.MultiClass.neural_network_margin_bound_odd_sigmoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:48.735978+00:00
-- url     : https://prove2.me/theorems/cc209260-55ca-5f27-9e1b-73642e42e580
-- title:
--   Neural network margin bound for odd sigmoids: factor $\prod_j(L_jA_j+1)$ in place of $\prod_j(2L_jA_j+1)$ (KP Remark after Thm 13)
-- statement:
--   This is the odd-sigmoid version of Theorem 13 of Koltchinskii and Panchenko, from the Remark after its proof: when every sigmoid $\sigma_j$ is odd, the factor $2L_jA_j+1$ in the margin bound for feedforward neural networks improves to $L_jA_j+1$. It is stated with the $\log\log$ term that the proof (via Theorem 2) produces.
--
--   Let $\mathcal H=\{h_j:j\in\iota\}$ be a countable, nonempty, uniformly bounded family of measurable base functions $S\to\mathbb R$. For $j\ge1$ let $\sigma_j:\mathbb R\to\mathbb R$ be $L_j$-Lipschitz and odd, $\sigma_j(-u)=-\sigma_j(u)$, and let $A_j\ge0$. Define the classes of networks $\mathcal H_0=\mathcal H$ and
--   $$
--   \mathcal H_j=\Big\{x\mapsto\sigma_j\Big(\sum_{i=1}^mw_ih_i(x)\Big):\ m\ge0,\ h_i\in\mathcal H_{j-1},\ \|w\|_{\ell_1}\le A_j\Big\}\cup\mathcal H_{j-1},
--   $$
--   so $\mathcal H_l=\mathcal H_l(A_1,\dots,A_l)$ consists of the functions computed by networks with $l$ layers of neurons and real weights. Labelled examples $Z_i=(X_i,Y_i)\in S\times\{-1,1\}$ are i.i.d. with law $P$, $P_n$ is their empirical measure, $\tilde f(x,y)=yf(x)$, and
--   $$
--   G_n(\mathcal H)=\mathbb E\,\mathbb E_g\sup_{h\in\mathcal H}\Big|\frac1n\sum_{i=1}^ng_ih(X_i)\Big|
--   $$
--   is the Gaussian complexity of the base class, with $g_1,\dots,g_n$ i.i.d. standard normal. Let $\varphi$ be non-increasing, $L$-Lipschitz, with $\varphi\ge I_{(-\infty,0]}$. Then for all $l\ge0$, $n\ge1$ and $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathcal H_l:\ P\{\tilde f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\varphi\big(\tilde f/\delta\big)+\frac{2\sqrt{2\pi}L}{\delta}\prod_{j=1}^l(L_jA_j+1)\,G_n(\mathcal H)+\Big(\frac{\log\log_2(2\delta^{-1})}{n}\Big)^{1/2}\Big]+\frac{t+2}{\sqrt n}\Big\}\le2e^{-2t^2}.
--   $$
--
--   Typical sigmoids such as $\tanh$ are odd, so for them the depth dependence of the penalty is $\prod_j(L_jA_j+1)$, the bound stated in the paper's Remark.
--
--   **Formalization Note** The classes $\mathcal H_j$ are given as a sequence of sets satisfying the recursion above. Oddness replaces the paper's range condition $\sigma_j:\mathbb R\to[-1,1]$ and implies $\sigma_j(0)=0$. The printed statement omits the $\log\log$ term, which the proof (via Theorem 2) produces. The probability is the outer probability.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 6, Theorem 13 and the Remark following its proof (odd sigma_j: factor L_j A_j + 1), pp. 29-30 (arXiv version); with the loglog term of Theorem 2

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Pointwise

theorem neural_network_margin_bound_odd_sigmoid {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (σ : ℕ → ℝ → ℝ) (Lσ A : ℕ → ℝ) (hLσ : ∀ j, 0 ≤ Lσ j) (hA : ∀ j, 0 ≤ A j)
    (hodd : ∀ j u, σ j (-u) = -σ j u) (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lσ j * |u - v|)
    (Hf : ℕ → Set (S → ℝ)) (hHf0 : Hf 0 = Set.range H)
    (hHf : ∀ j, Hf (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        ∑ i, |w i| ≤ A (j + 1) ∧ (∀ i, h i ∈ Hf j) ∧
          f = fun x => σ (j + 1) (∑ i, w i * h i x)} ∪ Hf j)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (l n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Gn : ℝ := ∫ Z, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ Hf l,
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) +
          2 * Real.sqrt (2 * Real.pi) * L / δ *
            (∏ j ∈ range l, (Lσ (j + 1) * A (j + 1) + 1)) * Gn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
