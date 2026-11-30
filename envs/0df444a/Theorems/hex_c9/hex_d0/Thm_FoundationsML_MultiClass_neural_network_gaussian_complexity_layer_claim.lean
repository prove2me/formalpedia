-- Prove2me | Theorems.hex_c9.hex_d0.Thm_FoundationsML_MultiClass_neural_network_gaussian_complexity_layer_claim
-- name    : FoundationsML.MultiClass.neural_network_gaussian_complexity_layer_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:57:05.951215+00:00
-- url     : https://prove2.me/theorems/c9d0bee4-a3e9-58d8-9dc7-9c04444e9bcc
-- title:
--   Printed one-layer recursion $G_n(\mathcal H_1(A))\le(2LA+1)G_n(\mathcal H)$ (Koltchinskii–Panchenko, proof of Theorem 13)
-- statement:
--   This is the one-layer case of the Gaussian-complexity recursion stated in Koltchinskii and Panchenko's proof of Theorem 13 (neural networks). We formalize it as printed in order to test it; it is false when the sigmoid does not vanish at $0$.
--
--   Let $\mathcal H$ be a nonempty class of functions $S\to[-1,1]$. Let $\sigma:\mathbb R\to[-1,1]$ be $L$-Lipschitz, and let $A\ge0$. The one-layer class is
--   $$
--   \mathcal H_1(A)=\Big\{x\mapsto\sigma\Big(\sum_{k=1}^mw_kh_k(x)\Big):\ m\ge0,\ h_k\in\mathcal H,\ \sum_k|w_k|\le A\Big\}\cup\mathcal H .
--   $$
--   For a sample $X_1,\dots,X_n$ and i.i.d. standard Gaussians $g_1,\dots,g_n$, write
--   $$
--   G_n(\mathcal G)=\mathbb E\sup_{f\in\mathcal G}\Big|\frac1n\sum_{i=1}^ng_if(X_i)\Big| .
--   $$
--   The statement is
--   $$
--   G_n(\mathcal H_1(A))\le(2LA+1)\,G_n(\mathcal H).
--   $$
--
--   The paper derives this from (6.1)–(6.3) and iterates it to obtain $G_n(\mathcal H_l)\le\prod_{j=1}^l(2L_jA_j+1)G_n(\mathcal H)$. Step (6.2) applies Slepian's lemma to suprema of absolute values. That step ignores the value $Z_1(0)=n^{-1/2}\sum_ig_i\,\sigma(0)$ of the process at the zero combination, which is nonzero unless $\sigma(0)=0$.
--
--   **Formalization Note** The Gaussian expectation is the integral against $\gamma^{\otimes n}$, and suprema are `sSup`. The empty combination ($m=0$) computes the constant $\sigma(0)$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, proof of Theorem 13, pp. 29-30: (6.1), (6.2) 'By Slepian's Lemma ... E_g||n^{-1} sum g_i delta_{X_i}||_{G_l} <= 2 L_l E_g||n^{-1} sum g_i delta_{X_i}||_{G'_l}', (6.3), and 'It follows from the bounds (6.1)-(6.3) that E||n^{-1} sum g_i delta_{X_i}||_{H_l} <= (2 L_l A_l + 1) E||n^{-1} sum g_i delta_{X_i}||_{H_{l-1}}'

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem neural_network_gaussian_complexity_layer_claim {S : Type} (n : ℕ) (hn : 0 < n) (X : Fin n → S) (H : Set (S → ℝ))
    (hH : H.Nonempty) (hHb : ∀ h ∈ H, ∀ x, |h x| ≤ 1) (σ : ℝ → ℝ) (L A : ℝ) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hσb : ∀ u, |σ u| ≤ 1) (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    ∫ g, sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) ''
        ({f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = fun x => σ (∑ k, w k * hs k x)} ∪ H))
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      (2 * L * A + 1) * ∫ g, sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) '' H)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
