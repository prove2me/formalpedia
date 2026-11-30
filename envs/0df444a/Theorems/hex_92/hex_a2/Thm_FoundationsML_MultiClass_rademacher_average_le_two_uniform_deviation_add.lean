-- Prove2me | Theorems.hex_92.hex_a2.Thm_FoundationsML_MultiClass_rademacher_average_le_two_uniform_deviation_add
-- name    : FoundationsML.MultiClass.rademacher_average_le_two_uniform_deviation_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:28:16.124469+00:00
-- url     : https://prove2.me/theorems/92a29c69-5dfd-5683-9ca9-36e6d7490d3a
-- title:
--   Desymmetrization: $\mathbb E\|R_n\|_{\mathcal F}\le2\,\mathbb E\|P_n-P\|_{\mathcal F}+M/\sqrt n$
-- statement:
--   This is the desymmetrization inequality used in the proof of Theorem 9 of Koltchinskii and Panchenko. It shows that a class satisfying the bounded central limit property, $\mathbb E\|P_n-P\|_{\mathcal F}=O(n^{-1/2})$, also has Rademacher complexity $\mathbb E\|R_n\|_{\mathcal F}=O(n^{-1/2})$.
--
--   Let $(S,\mathcal A,P)$ be a probability space and $\mathcal F=\{f_j : j\in J\}$ a countable nonempty family of measurable functions with $|f_j|\le M$. Let $X_1,\dots,X_n$ ($n\ge1$) be i.i.d. with law $P$, let $P_n=n^{-1}\sum_{i=1}^n\delta_{X_i}$, and let $\varepsilon_1,\dots,\varepsilon_n$ be i.i.d. Rademacher signs independent of the sample. Then
--   $$
--   \mathbb E\sup_{j\in J}\Big|\frac1n\sum_{i=1}^n\varepsilon_if_j(X_i)\Big|\ \le\ 2\,\mathbb E\sup_{j\in J}\big|P_nf_j-Pf_j\big|+\frac M{\sqrt n}.
--   $$
--
--   The inequality is the converse of the symmetrization inequality $\mathbb E\|P_n-P\|_{\mathcal F}\le2\,\mathbb E\|R_n\|_{\mathcal F}$. The extra term $M/\sqrt n$ accounts for the non-centered functions: it bounds $\sup_f|Pf|\cdot\mathbb E|n^{-1}\sum_i\varepsilon_i|$.
--
--   **Formalization Note** The class is indexed by a countable type, so all suprema are measurable. The expectation over the signs is the exact average over $\{\pm1\}^n$, and the expectation over the sample is the integral against $P^n$.
-- source:
--   Koltchinskii and Panchenko, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, proof of Theorem 9 (p. 19): BCLT implies E||n^{-1} sum eps_i delta_{X_i}||_F = O(n^{-1/2}); standard desymmetrization, van der Vaart and Wellner, Weak Convergence and Empirical Processes (1996), Lemma 2.3.6; countable classes

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem rademacher_average_le_two_uniform_deviation_add {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hFb : ∀ j x, |F j x| ≤ M) (n : ℕ) (hn : 0 < n) :
    ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * ∫ X, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|
          ∂(Measure.pi fun _ : Fin n => P) +
        M / Real.sqrt n := by sorry

end FoundationsML.MultiClass
