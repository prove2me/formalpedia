-- Prove2me | Theorems.hex_87.hex_8e.Thm_FoundationsML_MultiClass_neural_network_gaussian_complexity_recursion_zero_sigmoid
-- name    : FoundationsML.MultiClass.neural_network_gaussian_complexity_recursion_zero_sigmoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:24:06.080135+00:00
-- url     : https://prove2.me/theorems/878e5be3-b7ca-5c1f-beca-daa81848a453
-- title:
--   Corrected network recursion $G_n(\mathcal H_l(A_1,\dots,A_l))\le\prod_{j=1}^l(2L_jA_j+1)\,G_n(\mathcal H)$ for sigmoids with $\sigma_j(0)=0$
-- statement:
--   This is the Gaussian complexity bound for feedforward neural networks from the proof of Koltchinskii and Panchenko's Theorem 13. It is stated with the extra hypothesis $\sigma_j(0)=0$ that the argument needs.
--
--   Let $\mathcal H$ be a class of functions $S\to\mathbb R$ (the base class). For $j\ge1$ let $\sigma_j:\mathbb R\to\mathbb R$ be $L_j$-Lipschitz with
--   $$
--   \sigma_j(0)=0,
--   $$
--   and let $A_j\ge0$, $L_j\ge0$. Define recursively $\mathcal H_0=\mathcal H$ and
--   $$
--   \mathcal H_j=\mathcal H_{j-1}\cup\Big\{x\mapsto\sigma_j\Big(\sum_{k=1}^mw_kh_k(x)\Big):\ m\ge0,\ h_k\in\mathcal H_{j-1},\ \sum_{k=1}^m|w_k|\le A_j\Big\}.
--   $$
--   This is the paper's class $\mathcal H_j(A_1,\dots,A_j)$ of functions computed by networks with $j$ layers of neurons and $\ell_1$-bounded weights.
--
--   Fix sample points $X_1,\dots,X_n\in S$ ($n\ge1$) and let $g_1,\dots,g_n$ be i.i.d. standard Gaussian. For a class $\mathcal F$ define the (conditional) Gaussian complexity
--   $$
--   G(\mathcal F)=\sup_{\mathcal F_0\subseteq\mathcal F\text{ finite}}\ \mathbb E_g\max_{f\in\mathcal F_0}\Big|\frac1n\sum_{i=1}^ng_if(X_i)\Big|\in[0,\infty].
--   $$
--   Then for every $l\ge0$,
--   $$
--   G(\mathcal H_l)\;\le\;\prod_{j=1}^l(2L_jA_j+1)\;G(\mathcal H).
--   $$
--
--   This is the inequality $G_n(\mathcal H_l(A_1,\dots,A_l))\le\prod_{j=1}^l(2L_jA_j+1)\,G_n(\mathcal H)$ that turns Theorem 2 into Theorem 13, here for every fixed sample. The hypothesis $\sigma_j(0)=0$ holds, for example, for odd sigmoids such as $\tanh$. Without it the recursion is false, see [neural_network_gaussian_complexity_layer_claim](p2m:theorem/c9d0bee4-a3e9-58d8-9dc7-9c04444e9bcc). The paper's sigmoids also take values in $[-1,1]$; that is not needed here, and the base class may be unbounded.
--
--   **Formalization Note** The expectation is the lower Lebesgue integral against $\gamma^{\otimes n}$, and the finite maximum is `Finset.sup` in `ENNReal`. The supremum over finite subclasses is the usual lattice definition of the expected supremum of a process. It needs no measurability of the supremum over the whole class, and it agrees with $\mathbb E\sup$ when the class is countable. The classes are given as a sequence `Hc` satisfying the recursion, which determines it uniquely.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, pp. 28-30: definition of H_j(A_1,...,A_j), Theorem 13 and its proof: 'it is enough to show that G_n(H'_l) = E||n^{-1} sum g_i delta_{X_i}||_{H'_l} <= prod_{j=1}^l (2 L_j A_j + 1) E||n^{-1} sum g_i delta_{X_i}||_H', via (6.1)-(6.3) (here with the needed extra hypothesis sigma_j(0) = 0)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem neural_network_gaussian_complexity_recursion_zero_sigmoid {S : Type} (n : ℕ) (hn : 0 < n) (X : Fin n → S) (H : Set (S → ℝ))
    (σ : ℕ → ℝ → ℝ) (L A : ℕ → ℝ) (hL : ∀ j, 0 ≤ L (j + 1)) (hA : ∀ j, 0 ≤ A (j + 1))
    (hσ0 : ∀ j, σ (j + 1) 0 = 0) (hσL : ∀ j u v, |σ (j + 1) u - σ (j + 1) v| ≤ L (j + 1) * |u - v|)
    (Hc : ℕ → Set (S → ℝ)) (hH0 : Hc 0 = H)
    (hstep : ∀ j, Hc (j + 1) = Hc j ∪ {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        (∀ k, h k ∈ Hc j) ∧ ∑ k, |w k| ≤ A (j + 1) ∧ f = fun x => σ (j + 1) (∑ k, w k * h k x)})
    (l : ℕ) :
    let G : Set (S → ℝ) → ENNReal := fun F => ⨆ (s : Finset (S → ℝ)) (_ : ↑s ⊆ F),
        ∫⁻ g, s.sup (fun h => ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
    G (Hc l) ≤ (∏ j ∈ Finset.range l, ENNReal.ofReal (2 * L (j + 1) * A (j + 1) + 1)) * G H := by sorry

end FoundationsML.MultiClass
