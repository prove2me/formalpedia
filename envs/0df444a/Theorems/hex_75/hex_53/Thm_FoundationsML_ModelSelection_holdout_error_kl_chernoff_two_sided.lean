-- Prove2me | Theorems.hex_75.hex_53.Thm_FoundationsML_ModelSelection_holdout_error_kl_chernoff_two_sided
-- name    : FoundationsML.ModelSelection.holdout_error_kl_chernoff_two_sided
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:21.784212+00:00
-- url     : https://prove2.me/theorems/7553e47e-c3a3-5499-84ab-10e349cd2cd7
-- title:
--   Two-sided Chernoff–Hoeffding KL bound: $\mathbb P[|\widehat R_S(h)-R|\ge\varepsilon]\le e^{-m\,\mathrm{kl}(R-\varepsilon\|R)}+e^{-m\,\mathrm{kl}(R+\varepsilon\|R)}$
-- statement:
--   The two-sided Chernoff–Hoeffding bound for the hold-out error of a fixed hypothesis, in its sharp relative-entropy form.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R=R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical (hold-out) error on $S$. Then for every $\varepsilon\ge0$ with $0<R-\varepsilon$ and $R+\varepsilon<1$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\big[|\widehat R_S(h)-R|\ge\varepsilon\big]\le e^{-m\,\mathrm{kl}(R-\varepsilon\,\|\,R)}+e^{-m\,\mathrm{kl}(R+\varepsilon\,\|\,R)},$$
--   where $\mathrm{kl}(q\|R)=q\log\frac qR+(1-q)\log\frac{1-q}{1-R}$ is the relative entropy between Bernoulli distributions.
--
--   By Pinsker's inequality each exponent is at least $2m\varepsilon^2$, so this refines the two-sided Hoeffding bound $2e^{-2m\varepsilon^2}$ used for the validation error in the cross-validation analysis of Section 4.4. The refinement is substantial when $R$ is close to $0$ or $1$.
--
--   **Formalization Note.** No measurability of the event is required; the probability is Lean's outer measure.
-- source:
--   W. Hoeffding, Probability inequalities for sums of bounded random variables, JASA 58 (1963), Theorem 1 (relative-entropy form, both tails); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (Chernoff bounds) and Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided relative-entropy (Chernoff–Hoeffding) bound for the hold-out error of a fixed
hypothesis (Hoeffding 1963, Theorem 1; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Appendix D and Section 4.4): for `0 < R − ε`, `R + ε < 1`,
`P[|R̂_S(h) − R| ≥ ε] ≤ exp(−m·kl(R−ε ‖ R)) + exp(−m·kl(R+ε ‖ R))`. -/
theorem holdout_error_kl_chernoff_two_sided {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 ≤ ε) (hlo : 0 < GeneralizationError D c h - ε)
    (hhi : GeneralizationError D c h + ε < 1) :
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      Real.exp (-(m * ((GeneralizationError D c h - ε) *
          Real.log ((GeneralizationError D c h - ε) / GeneralizationError D c h) +
        (1 - (GeneralizationError D c h - ε)) *
          Real.log ((1 - (GeneralizationError D c h - ε)) / (1 - GeneralizationError D c h))))) +
      Real.exp (-(m * ((GeneralizationError D c h + ε) *
          Real.log ((GeneralizationError D c h + ε) / GeneralizationError D c h) +
        (1 - (GeneralizationError D c h + ε)) *
          Real.log ((1 - (GeneralizationError D c h + ε)) / (1 - GeneralizationError D c h))))) := by sorry

end FoundationsML.ModelSelection
