-- Prove2me | Theorems.hex_58.hex_b7.Thm_FoundationsML_MultiClass_levy_distance_uniform_rademacher_bound
-- name    : FoundationsML.MultiClass.levy_distance_uniform_rademacher_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:17:19.854133+00:00
-- url     : https://prove2.me/theorems/58b75eb1-61b2-5353-bb8a-b2c5b2208aa9
-- title:
--   Uniform Lévy-distance bound: $\sup_f L(F_{n,f},F_f)\le2\sqrt{\mathbb E\|R_n\|+Mn^{-1/2}}+t/\sqrt n$ w.p. $\ge1-e^{-2t^2}$
-- statement:
--   This is Theorem 10 of Koltchinskii and Panchenko, a uniform bound on the Lévy distance between the true and empirical distribution functions of the functions in a uniformly bounded class. It drives their Glivenko–Cantelli and rate results for margin distributions (Theorems 7–9), here for countable classes.
--
--   Let $(S,\mathcal A,P)$ be a probability space, let $M>0$, and let $\mathcal F=\{f_j : j\in J\}$ be a countable nonempty family of measurable functions $f_j:S\to[-M,M]$. Let $X_1,\dots,X_n$ ($n\ge1$) be i.i.d. with law $P$, and let $P_n=n^{-1}\sum_{i=1}^n\delta_{X_i}$. For $f\in\mathcal F$ write
--   $$
--   F_f(y)=P\{f\le y\},\qquad F_{n,f}(y)=P_n\{f\le y\}=\frac1n\#\{i\le n: f(X_i)\le y\},
--   $$
--   and let
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon\ \text{ and }\ G(t)\le F(t+\varepsilon)+\varepsilon\ \text{ for all } t\in\mathbb R\}
--   $$
--   be the Lévy distance. Let $\varepsilon_1,\dots,\varepsilon_n$ be i.i.d. Rademacher signs independent of the sample, and
--   $$
--   \mathbb E\|R_n\|_{\mathcal F}=\mathbb E\sup_{f\in\mathcal F}\Big|\frac1n\sum_{i=1}^n\varepsilon_if(X_i)\Big| .
--   $$
--   Then for every $t>0$,
--   $$
--   \mathbb P\Big\{\sup_{f\in\mathcal F}L(F_{n,f},F_f)\ \ge\ 2\sqrt{\mathbb E\|R_n\|_{\mathcal F}+Mn^{-1/2}}+\frac t{\sqrt n}\Big\}\ \le\ \exp\{-2t^2\}.
--   $$
--
--   The square root of the Rademacher complexity is the price of passing from expectations of Lipschitz functions to distribution functions: smoothing the indicator of $\{f\le y\}$ over a window of width $\delta$ costs $\delta$ in the Lévy distance and a factor $1/\delta$ in the complexity, and the window $\delta=2\sqrt{\mathbb E\|R_n\|_{\mathcal F}+Mn^{-1/2}}$ balances the two.
--
--   **Formalization Note** The class is indexed by a countable type, which makes every supremum over the class measurable; the paper assumes measurability of such suprema tacitly. The expectation over the signs is the exact average over $\{\pm1\}^n$, and the expectation over the sample is the integral against $P^n$. The Lévy distance is written as an infimum of reals.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, Section 4, Theorem 10 (p. 17-18) with its proof (eq. (4.3)); countable classes

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem levy_distance_uniform_rademacher_bound {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | 2 * Real.sqrt (Rn + M / Real.sqrt n) + t / Real.sqrt n ≤
        ⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal)} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
