-- Prove2me | Theorems.hex_c6.hex_71.Thm_FoundationsML_ModelSelection_single_hypothesis_empirical_upper_three_halves
-- name    : FoundationsML.ModelSelection.single_hypothesis_empirical_upper_three_halves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:21:59.721136+00:00
-- url     : https://prove2.me/theorems/c6717709-8c61-536d-b0fa-c0537a1afd92
-- title:
--   Factor-$\tfrac32$ upper bound: $\widehat R_S(h)\le\frac32R(h)+\frac2m\log\frac1\delta$
-- statement:
--   A fast-rate upper bound on the empirical error of a single fixed hypothesis: up to a factor $\tfrac32$, the empirical error does not exceed the true error by more than $O(\log(1/\delta)/m)$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable. For a sample $S\sim D^m$ with $m\ge1$, write $\widehat R_S(h)$ for the empirical error and $R(h)$ for the generalization error. Then for every $\delta>0$, with probability at least $1-\delta$,
--   $$\widehat R_S(h)\le\frac32\,R(h)+\frac{2}{m}\log\frac1\delta .$$
--
--   In the proof of Theorem 4.4, the hypothesis $h_{\mathrm{SRM}}$ is fixed once the training sample $S_1$ is fixed, and its validation error is controlled by a one-sided Hoeffding bound $\widehat R_{S_2}(h)\le R(h)+\sqrt{\log(1/\delta)/(2m)}$. This statement is the multiplicative counterpart: the deviation term $\frac2m\log\frac1\delta$ replaces the square root, at the cost of the factor $\tfrac32$. It is the upper-side companion of the factor-two lower bound $R(h)\le2\widehat R_S(h)+\frac2m\log\frac1\delta$.
--
--   **Formalization Note.** For $\delta\ge1$ the bound is trivial. The case $\delta>1$ is allowed, since then $1-\delta<0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, proof of Theorem 4.4 (one-sided bound for the fixed hypothesis h_SRM on S2), pp. 69-70; exponential-moment (Chernoff) bound of Appendix D in place of Hoeffding's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Multiplicative upper deviation of the empirical (validation) error of a fixed hypothesis,
the one-hypothesis bound used for `h_SRM` in the proof of Theorem 4.4 (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4, pp. 69-70), in fast-rate form:
with probability at least `1 − δ`, `R̂_S(h) ≤ (3/2) R(h) + 2 log(1/δ)/m`. -/
theorem single_hypothesis_empirical_upper_three_halves {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h ≤
          3 / 2 * GeneralizationError D c h + 2 * Real.log (1 / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
