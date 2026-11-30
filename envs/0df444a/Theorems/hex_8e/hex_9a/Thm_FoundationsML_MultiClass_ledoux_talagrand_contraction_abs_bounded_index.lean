-- Prove2me | Theorems.hex_8e.hex_9a.Thm_FoundationsML_MultiClass_ledoux_talagrand_contraction_abs_bounded_index
-- name    : FoundationsML.MultiClass.ledoux_talagrand_contraction_abs_bounded_index
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:49.354445+00:00
-- url     : https://prove2.me/theorems/8e9a23d2-0563-536c-b26f-d45726f50c04
-- title:
--   Contraction principle with absolute values: $\mathbb E\sup_T|\sum\varepsilon_i\varphi_i(t_i)|\le2\,\mathbb E\sup_T|\sum\varepsilon_it_i|$ (Ledoux–Talagrand 4.12)
-- statement:
--   This is the absolute-value form of the Ledoux–Talagrand contraction inequality (Ledoux and Talagrand, *Probability in Banach Spaces*, Theorem 4.12), in the form used by Koltchinskii and Panchenko in the proofs of Lemma 2 and Theorem 10.
--
--   Let $T\subseteq\mathbb R^n$ be a nonempty bounded set, let $\varepsilon_1,\dots,\varepsilon_n$ be independent Rademacher signs, and let $\varphi_1,\dots,\varphi_n:\mathbb R\to\mathbb R$ be contractions vanishing at the origin:
--   $$
--   |\varphi_i(a)-\varphi_i(b)|\le|a-b|,\qquad\varphi_i(0)=0 .
--   $$
--   Then
--   $$
--   \mathbb E\sup_{t\in T}\Big|\sum_{i=1}^n\varepsilon_i\varphi_i(t_i)\Big|\ \le\ 2\,\mathbb E\sup_{t\in T}\Big|\sum_{i=1}^n\varepsilon_it_i\Big| .
--   $$
--
--   Applied with $t_i=f(X_i)$ and $\varphi_i=\varphi$, it shows that composing a class with a Lipschitz function vanishing at $0$ at most doubles its Rademacher complexity (with absolute values), up to the Lipschitz constant. For example, $R_n(\varphi\circ\mathcal F)\le2L(\varphi)R_n(\mathcal F)$.
--
--   **Formalization Note** The expectation over the signs is the average over the $2^n$ sign vectors, and the suprema are `⨆` over the subtype of $T$; boundedness of $T$ makes them finite. The proof derives the bound from the convex form of the contraction principle for bounded index sets (platform theorem `ledoux_talagrand_convex_contraction_bounded_index`).
-- source:
--   Ledoux and Talagrand, Probability in Banach Spaces (Springer 1991), Theorem 4.12, p. 112; as used in Koltchinskii and Panchenko, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, proofs of Lemma 2 (p. 23) and Theorem 10 (p. 18); bounded index sets T in R^n with genuine suprema

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem ledoux_talagrand_contraction_abs_bounded_index {n : ℕ} (T : Set (Fin n → ℝ)) (hT : Bornology.IsBounded T) (hne : T.Nonempty)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ t : T, |∑ i, (if s i then 1 else -1) * φ i ((t : Fin n → ℝ) i)|) ≤
      2 * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ t : T, |∑ i, (if s i then 1 else -1) * (t : Fin n → ℝ) i|)) := by sorry

end FoundationsML.MultiClass
