-- Prove2me | Theorems.hex_56.hex_15.Thm_FoundationsML_MultiClass_neural_network_gaussian_complexity_recursion_odd_sigmoid
-- name    : FoundationsML.MultiClass.neural_network_gaussian_complexity_recursion_odd_sigmoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:13.849594+00:00
-- url     : https://prove2.me/theorems/5615ef2e-1d9c-58c2-97d2-c0391ab66973
-- title:
--   Odd-sigmoid network recursion $G_n(\mathcal H_l(A_1,\dots,A_l))\le\prod_{j=1}^l(L_jA_j+1)\,G_n(\mathcal H)$
-- statement:
--   This is the improved Gaussian complexity bound for feedforward neural networks with odd sigmoids, stated by Koltchinskii and Panchenko in the Remark after Theorem 13.
--
--   Let $\mathcal H$ be a class of functions $S\to\mathbb R$ (the base class). For $j\ge1$ let $\sigma_j:\mathbb R\to\mathbb R$ be odd, $\sigma_j(-u)=-\sigma_j(u)$, and $L_j$-Lipschitz, and let $A_j\ge0$, $L_j\ge0$. Define recursively $\mathcal H_0=\mathcal H$ and
--   $$
--   \mathcal H_j=\mathcal H_{j-1}\cup\Big\{x\mapsto\sigma_j\Big(\sum_{k=1}^mw_kh_k(x)\Big):\ m\ge0,\ h_k\in\mathcal H_{j-1},\ \sum_{k=1}^m|w_k|\le A_j\Big\}.
--   $$
--   This is the paper's class $\mathcal H_j(A_1,\dots,A_j)$ of functions computed by feedforward networks with $j$ layers of neurons and $\ell_1$-bounded weights.
--
--   Fix sample points $X_1,\dots,X_n\in S$ ($n\ge1$) and let $g_1,\dots,g_n$ be i.i.d. standard Gaussian. For a class $\mathcal F$ let
--   $$
--   G(\mathcal F)=\sup_{\mathcal F_0\subseteq\mathcal F\text{ finite}}\ \mathbb E_g\max_{f\in\mathcal F_0}\Big|\frac1n\sum_{i=1}^ng_if(X_i)\Big|\in[0,\infty].
--   $$
--   Then for every $l\ge0$,
--   $$
--   G(\mathcal H_l)\;\le\;\prod_{j=1}^l(L_jA_j+1)\;G(\mathcal H).
--   $$
--
--   Compared with the general factor $\prod_j(2L_jA_j+1)$ of Theorem 13, valid when $\sigma_j(0)=0$, oddness removes the factor $2$ in each layer. This improves the complexity penalty in the margin bounds for networks with sigmoids such as $\tanh$.
--
--   **Formalization Note** The expectation is the lower Lebesgue integral against $\gamma^{\otimes n}$, and the finite maximum is `Finset.sup` in `ENNReal`. The supremum over finite subclasses is the lattice definition of the expected supremum, which agrees with $\mathbb E\sup$ for countable classes and needs no measurability. The classes are given as a sequence `Hc` satisfying the recursion.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, Remark after Theorem 13, p. 30: 'If the sigmoids are odd functions, the same factor in the case of general feedforward architecture of the network becomes prod_{j=1}^l (L_j A_j + 1)'; classes H_j(A_1,...,A_j) as defined on p. 29

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem neural_network_gaussian_complexity_recursion_odd_sigmoid {S : Type} (n : ℕ) (hn : 0 < n) (X : Fin n → S) (H : Set (S → ℝ))
    (σ : ℕ → ℝ → ℝ) (L A : ℕ → ℝ) (hL : ∀ j, 0 ≤ L (j + 1)) (hA : ∀ j, 0 ≤ A (j + 1))
    (hodd : ∀ j u, σ (j + 1) (-u) = -σ (j + 1) u) (hσL : ∀ j u v, |σ (j + 1) u - σ (j + 1) v| ≤ L (j + 1) * |u - v|)
    (Hc : ℕ → Set (S → ℝ)) (hH0 : Hc 0 = H)
    (hstep : ∀ j, Hc (j + 1) = Hc j ∪ {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        (∀ k, h k ∈ Hc j) ∧ ∑ k, |w k| ≤ A (j + 1) ∧ f = fun x => σ (j + 1) (∑ k, w k * h k x)})
    (l : ℕ) :
    let G : Set (S → ℝ) → ENNReal := fun F => ⨆ (s : Finset (S → ℝ)) (_ : ↑s ⊆ F),
        ∫⁻ g, s.sup (fun h => ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
    G (Hc l) ≤ (∏ j ∈ Finset.range l, ENNReal.ofReal (L (j + 1) * A (j + 1) + 1)) * G H := by sorry

end FoundationsML.MultiClass
