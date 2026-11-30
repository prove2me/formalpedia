-- Prove2me | Theorems.hex_57.hex_76.Thm_FoundationsML_ModelSelection_holdout_error_multiplicative_chernoff_two_sided
-- name    : FoundationsML.ModelSelection.holdout_error_multiplicative_chernoff_two_sided
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:31.995139+00:00
-- url     : https://prove2.me/theorems/5776dbd8-68dc-54ac-9578-71cf84185781
-- title:
--   Two-sided multiplicative Chernoff: $\mathbb P[|\widehat R_S(h)-R(h)|\ge\gamma R(h)]\le2e^{-mR(h)\gamma^2/3}$
-- statement:
--   The empirical error of a fixed hypothesis approximates its true error to within a relative factor $1\pm\gamma$, except with probability exponentially small in $mR(h)\gamma^2$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical (hold-out) error on $S$. Then for every $\gamma\in[0,1]$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\Big[\big|\widehat R_S(h)-R(h)\big|\ge\gamma\,R(h)\Big]\le2\exp\Big(-\frac{m\,R(h)\,\gamma^2}{3}\Big).$$
--
--   This is the textbook two-sided multiplicative Chernoff bound. It combines `holdout_error_multiplicative_chernoff_lower` (exponent $mR\gamma^2/2$) and `holdout_error_multiplicative_chernoff_upper` (exponent $mR\gamma^2/(2+\gamma)\ge mR\gamma^2/3$ for $\gamma\le1$). A hold-out sample of size $m=O\big(\log(1/\delta)/(\gamma^2R(h))\big)$ therefore estimates $R(h)$ to relative accuracy $\gamma$.
--
--   **Formalization Note.** No measurability of the event is required; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (multiplicative Chernoff bounds, two-sided form); applied to the validation error of Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided multiplicative Chernoff bound for the hold-out (empirical) error of a fixed
hypothesis (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Appendix D; Section 4.5): for `0 ≤ γ ≤ 1`,
`P[|R̂_S(h) − R(h)| ≥ γ R(h)] ≤ 2 exp(−m R(h) γ² / 3)`. -/
theorem holdout_error_multiplicative_chernoff_two_sided {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (Measure.pi (fun _ : Fin m => D)
        {S | γ * GeneralizationError D c h ≤
          |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      2 * Real.exp (-(m * GeneralizationError D c h * γ ^ 2 / 3)) := by sorry

end FoundationsML.ModelSelection
