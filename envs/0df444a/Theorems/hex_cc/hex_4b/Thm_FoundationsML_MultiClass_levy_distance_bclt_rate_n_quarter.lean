-- Prove2me | Theorems.hex_cc.hex_4b.Thm_FoundationsML_MultiClass_levy_distance_bclt_rate_n_quarter
-- name    : FoundationsML.MultiClass.levy_distance_bclt_rate_n_quarter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:32:38.628226+00:00
-- url     : https://prove2.me/theorems/cc4b549a-d314-5058-8e2f-108381b41c93
-- title:
--   BCLT classes: $\sup_{f}L(F_{n,f},F_f)=O_P(n^{-1/4})$ (Koltchinskii–Panchenko, Thm 9)
-- statement:
--   This is the first statement of Theorem 9 of Koltchinskii and Panchenko: for a uniformly bounded class with the bounded central limit property, the Lévy distance between empirical and true distribution functions is of order $n^{-1/4}$ in probability, uniformly over the class.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $M>0$, and $\mathcal F=\{f_j : j\in J\}$ a countable nonempty family of measurable functions $f_j:S\to[-M,M]$. For $n\ge1$ let $X_1,\dots,X_n$ be i.i.d. with law $P$, $P_n=n^{-1}\sum_{i=1}^n\delta_{X_i}$, $F_f(y)=P\{f\le y\}$, $F_{n,f}(y)=P_n\{f\le y\}$, and let $L$ be the Lévy distance,
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \ \forall t\}.
--   $$
--   Put $D_n=\sup_{f\in\mathcal F}L(F_{n,f},F_f)$. Suppose $\mathcal F\in BCLT(P)$ with constant $C_0$, that is,
--   $$
--   \mathbb E\|P_n-P\|_{\mathcal F}=\mathbb E\sup_{f\in\mathcal F}|P_nf-Pf|\le\frac{C_0}{\sqrt n}\qquad\text{for all } n\ge1 .
--   $$
--   Then:
--
--   1. for all $n\ge1$ and $t>0$, with $C=8C_0+4M$,
--   $$
--   \mathbb P\Big\{D_n\ge\Big(\frac C{\sqrt n}+\frac{4M}{\sqrt n}\Big)^{1/2}+\frac t{\sqrt n}\Big\}\le\exp\{-2t^2\};
--   $$
--   2. $D_n=O_P(n^{-1/4})$: for every $\varepsilon>0$ there is $u$ with $\mathbb P\{n^{1/4}D_n\ge u\}\le\varepsilon$ for all $n\ge1$. In particular $\lim_{u\to\infty}\limsup_{n\to\infty}\mathbb P\{n^{1/4}D_n\ge u\}=0$.
--
--   The $n^{-1/4}$ rate is the square root of the parametric rate $n^{-1/2}$ of $\mathbb E\|P_n-P\|_{\mathcal F}$. It is the price of controlling distribution functions, rather than expectations, uniformly over the class.
--
--   **Formalization Note** The class is indexed by a countable type, so all suprema are measurable. The BCLT condition is stated with an explicit constant $C_0$. For each $n$ the sample space is $S^n$ with the product measure $P^n$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, Section 4, Theorem 9 first statement (p. 17) and its proof (p. 19); countable classes, BCLT with explicit constant

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem levy_distance_bclt_rate_n_quarter {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) (C₀ : ℝ)
    (hBCLT : ∀ n : ℕ, 0 < n →
      ∫ X, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|
          ∂(Measure.pi fun _ : Fin n => P) ≤ C₀ / Real.sqrt n) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    let D : (n : ℕ) → (Fin n → S) → ℝ := fun n X => ⨆ j : ι, Lev
      (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
      (fun y => (P {x | F j x ≤ y}).toReal)
    (∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P)
        {X | Real.sqrt ((8 * C₀ + 4 * M) / Real.sqrt n + 4 * M / Real.sqrt n) + t / Real.sqrt n ≤
          D n X} ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ u : ℝ, ∀ n : ℕ, 0 < n →
      (Measure.pi fun _ : Fin n => P) {X | u ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * D n X} ≤
        ENNReal.ofReal ε) := by sorry

end FoundationsML.MultiClass
