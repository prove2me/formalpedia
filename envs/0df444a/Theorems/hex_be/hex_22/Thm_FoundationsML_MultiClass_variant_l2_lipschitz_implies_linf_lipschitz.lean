-- Prove2me | Theorems.hex_be.hex_22.Thm_FoundationsML_MultiClass_variant_l2_lipschitz_implies_linf_lipschitz
-- name    : FoundationsML.MultiClass.variant_l2_lipschitz_implies_linf_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:58.47013+00:00
-- url     : https://prove2.me/theorems/be22fbf5-f446-51fe-92c2-5897402c5a90
-- title:
--   Variant-$\ell_2$ $(L_1,L_2)$-Lipschitz $\Rightarrow$ $(L_1\sqrt c+L_2)$-Lipschitz w.r.t. $\ell_\infty$, via $\|t\|_2\le\sqrt c\|t\|_\infty$
-- statement:
--   This is the norm comparison used in Section 4.5 of Lei, Dogan, Zhou and Kloft to compare the Gaussian-complexity bound (29a) with the covering-number bound (29b): Lipschitz continuity with respect to the paper's variant of the $\ell_2$-norm (Definition 2) implies Lipschitz continuity with respect to the $\ell_\infty$-norm, at the cost of a factor $\sqrt c$.
--
--   Let $c\ge1$, $y\in\{1,\dots,c\}$, $L_1,L_2\ge0$, and let $\Psi:\mathbb R^c\to\mathbb R$ satisfy
--   $$
--   |\Psi(u)-\Psi(v)|\le L_1\|u-v\|_2+L_2|u_y-v_y|\qquad\text{for all }u,v\in\mathbb R^c .
--   $$
--   Then:
--
--   1. $\|t\|_2\le\sqrt c\,\|t\|_\infty$ for every $t\in\mathbb R^c$;
--   2. $\Psi$ is $(L_1\sqrt c+L_2)$-Lipschitz with respect to the $\ell_\infty$-norm:
--   $$
--   |\Psi(u)-\Psi(v)|\le\big(L_1\sqrt c+L_2\big)\|u-v\|_\infty .
--   $$
--
--   In the paper's discussion this explains why (29b) beats (29a) by a factor $\sqrt c$ when the $\ell_\infty$-constant $L$ and the $\ell_2$-constant $L_1$ are of the same order, while (29a) is better when $L_1=O(c^{-1/2}L)$. The lemma also makes Corollaries 9 and 10 applicable to every loss satisfying Definition 2, with $L=L_1\sqrt c+L_2$.
--
--   **Formalization Note** $\|t\|_\infty$ is written as `Finset.sup'` of $|t_j|$ over all coordinates.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.5, discussion after (29a)-(29b), p. 19 (inequality ||t||_2 <= sqrt(c)||t||_inf), with Definition 2 (eq. (6)), p. 9

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem variant_l2_lipschitz_implies_linf_lipschitz {c : ℕ} (hc : 1 ≤ c) (y : Fin c) (Ψ : (Fin c → ℝ) → ℝ) (L1 L2 : ℝ)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ u v : Fin c → ℝ, |Ψ u - Ψ v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|) :
    (∀ t : Fin c → ℝ, Real.sqrt (∑ j, t j ^ 2) ≤
      Real.sqrt c * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |t j|)) ∧
    ∀ u v : Fin c → ℝ, |Ψ u - Ψ v| ≤
      (L1 * Real.sqrt c + L2) * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |u j - v j|) := by sorry

end FoundationsML.MultiClass
