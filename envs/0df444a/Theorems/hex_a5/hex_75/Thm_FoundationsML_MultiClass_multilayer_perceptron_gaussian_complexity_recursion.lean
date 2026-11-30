-- Prove2me | Theorems.hex_a5.hex_75.Thm_FoundationsML_MultiClass_multilayer_perceptron_gaussian_complexity_recursion
-- name    : FoundationsML.MultiClass.multilayer_perceptron_gaussian_complexity_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:31:59.761044+00:00
-- url     : https://prove2.me/theorems/a575e261-127d-5305-9c04-101a4883d78c
-- title:
--   Multilayer perceptrons: $G_n(\mathcal M_l)\le\prod_j 2L_jA_j\,G_n(\mathcal H)$ if $\sigma_j(0)=0$, and $\le\prod_jL_jA_j\,G_n(\mathcal H)$ for odd $\sigma_j$
-- statement:
--   This is the multilayer-perceptron case of the Remark after Koltchinskii and Panchenko's Theorem 13. In a multilayer perceptron the neurons of each layer receive inputs only from the previous layer, and the per-layer factor $2L_jA_j+1$ improves to $2L_jA_j$, or to $L_jA_j$ for odd sigmoids.
--
--   Let $\mathcal H$ be a class of functions $S\to\mathbb R$. For $j\ge1$ let $\sigma_j:\mathbb R\to\mathbb R$ be $L_j$-Lipschitz ($L_j\ge0$) and $A_j\in\mathbb R$. Define $\mathcal M_0=\mathcal H$ and
--   $$
--   \mathcal M_j=\Big\{x\mapsto\sigma_j\Big(\sum_{k=1}^mw_kh_k(x)\Big):\ m\ge0,\ h_k\in\mathcal M_{j-1},\ \sum_{k=1}^m|w_k|\le A_j\Big\},
--   $$
--   the functions computed by $j$-layer perceptrons with $\ell_1$-bounded weights.
--
--   Fix $X_1,\dots,X_n\in S$ ($n\ge1$), let $g_1,\dots,g_n$ be i.i.d. standard Gaussian, and let
--   $$
--   G(\mathcal F)=\sup_{\mathcal F_0\subseteq\mathcal F\text{ finite}}\ \mathbb E_g\max_{f\in\mathcal F_0}\Big|\frac1n\sum_{i=1}^ng_if(X_i)\Big| .
--   $$
--   Then for every $l\ge0$:
--
--   1. if $\sigma_j(0)=0$ for all $j$,
--   $$
--   G(\mathcal M_l)\le\prod_{j=1}^l2L_jA_j\;G(\mathcal H);
--   $$
--   2. if every $\sigma_j$ is odd,
--   $$
--   G(\mathcal M_l)\le\prod_{j=1}^lL_jA_j\;G(\mathcal H).
--   $$
--
--   The hypothesis $\sigma_j(0)=0$ in item 1 is needed. With a constant sigmoid ($L_j=0$) the right side vanishes while the left side does not, see [neural_network_gaussian_complexity_layer_claim](p2m:theorem/c9d0bee4-a3e9-58d8-9dc7-9c04444e9bcc).
--
--   **Formalization Note** The expectation is the lower Lebesgue integral against $\gamma^{\otimes n}$, and the finite maximum is `Finset.sup` in `ENNReal`; $G$ is the lattice definition of the expected supremum. The classes are a sequence `Mc` satisfying the recursion. When $\prod_jL_jA_j$ involves a negative $A_j$, `ENNReal.ofReal` maps the factor to $0$; the bound still holds, because then no neuron has weights with $\sum_k|w_k|\le A_j$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, Remark after Theorem 13, p. 30: 'in the case of multilayer perceptrons (in which the neurons in each layer are linked only to the neurons in the previous layer) the factor prod_{j=1}^l (2 L_j A_j + 1) in the bound of the theorem can be replaced by prod_{j=1}^l (2 L_j A_j). If the sigmoids are odd functions, ... in the case of multilayer perceptrons prod_{j=1}^l L_j A_j' (first part with the needed extra hypothesis sigma_j(0) = 0)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem multilayer_perceptron_gaussian_complexity_recursion {S : Type} (n : ℕ) (hn : 0 < n) (X : Fin n → S) (H : Set (S → ℝ))
    (σ : ℕ → ℝ → ℝ) (L A : ℕ → ℝ) (hL : ∀ j, 0 ≤ L (j + 1))
    (hσL : ∀ j u v, |σ (j + 1) u - σ (j + 1) v| ≤ L (j + 1) * |u - v|)
    (Mc : ℕ → Set (S → ℝ)) (hM0 : Mc 0 = H)
    (hstep : ∀ j, Mc (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        (∀ k, h k ∈ Mc j) ∧ ∑ k, |w k| ≤ A (j + 1) ∧ f = fun x => σ (j + 1) (∑ k, w k * h k x)})
    (l : ℕ) :
    let G : Set (S → ℝ) → ENNReal := fun F => ⨆ (s : Finset (S → ℝ)) (_ : ↑s ⊆ F),
        ∫⁻ g, s.sup (fun h => ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
    ((∀ j, σ (j + 1) 0 = 0) →
      G (Mc l) ≤ (∏ j ∈ Finset.range l, ENNReal.ofReal (2 * L (j + 1) * A (j + 1))) * G H) ∧
    ((∀ j u, σ (j + 1) (-u) = -σ (j + 1) u) →
      G (Mc l) ≤ (∏ j ∈ Finset.range l, ENNReal.ofReal (L (j + 1) * A (j + 1))) * G H) := by sorry

end FoundationsML.MultiClass
