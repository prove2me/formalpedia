-- Prove2me | Theorems.hex_81.hex_2c.Thm_FoundationsML_ModelSelection_holdout_error_kl_chernoff_lower
-- name    : FoundationsML.ModelSelection.holdout_error_kl_chernoff_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:29:00.866179+00:00
-- url     : https://prove2.me/theorems/812ca3db-364d-404e-9dd2-ed59547b6665
-- title:
--   Chernoff–Hoeffding KL bound for the hold-out error: $\mathbb P[\widehat R_S(h)\le q]\le e^{-m\,\mathrm{kl}(q\|R(h))}$
-- statement:
--   The sharpest exponential bound on the probability that the hold-out error of a fixed hypothesis underestimates its true error.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R=R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical (hold-out) error on $S$. Then for every $q$ with $0<q\le R<1$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\big[\widehat R_S(h)\le q\big]\le\exp\big(-m\,\mathrm{kl}(q\,\|\,R)\big),\qquad\mathrm{kl}(q\,\|\,R)=q\log\frac qR+(1-q)\log\frac{1-q}{1-R},$$
--   where $\mathrm{kl}$ is the relative entropy between Bernoulli distributions with parameters $q$ and $R$.
--
--   This is the Chernoff bound with the optimal exponential parameter. By Pinsker's inequality, $\mathrm{kl}(q\|R)\ge2(R-q)^2$, so it implies the Hoeffding bound used in Section 4.4. Since $\mathrm{kl}(q\|R)\ge(R-q)^2/(2R)$, it also implies the multiplicative Chernoff bound `holdout_error_multiplicative_chernoff_lower`.
--
--   **Formalization Note.** The boundary cases are excluded. For $q=0$ the exact value $(1-R)^m$ is `zero_empirical_error_probability`; for $R=1$ the event $\{\widehat R_S\le q\}$ with $q<1$ is null.
-- source:
--   W. Hoeffding, Probability inequalities for sums of bounded random variables, JASA 58 (1963), Theorem 1 (relative-entropy form, applied to the lower tail); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (Chernoff bounds) and Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Relative-entropy (Chernoff–Hoeffding) lower-tail bound for the hold-out error of a fixed
hypothesis (Hoeffding 1963, Theorem 1; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Appendix D and Section 4.4): for `0 < q ≤ R(h) < 1`,
`P[R̂_S(h) ≤ q] ≤ exp(−m·kl(q ‖ R(h)))`. -/
theorem holdout_error_kl_chernoff_lower {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (q : ℝ) (hq0 : 0 < q) (hqR : q ≤ GeneralizationError D c h)
    (hR1 : GeneralizationError D c h < 1) :
    (Measure.pi (fun _ : Fin m => D) {S | EmpiricalError S c h ≤ q}).toReal ≤
      Real.exp (-(m * (q * Real.log (q / GeneralizationError D c h) +
        (1 - q) * Real.log ((1 - q) / (1 - GeneralizationError D c h))))) := by sorry

end FoundationsML.ModelSelection
