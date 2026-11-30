-- Prove2me | Theorems.hex_48.hex_d6.Thm_FoundationsML_ModelSelection_holdout_error_multiplicative_chernoff_lower
-- name    : FoundationsML.ModelSelection.holdout_error_multiplicative_chernoff_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:06.682924+00:00
-- url     : https://prove2.me/theorems/48d61ee3-5f79-5982-9114-c560ab679cc6
-- title:
--   Multiplicative Chernoff bound for the hold-out error: $\mathbb P[\widehat R_S(h)\le(1-\gamma)R(h)]\le e^{-mR(h)\gamma^2/2}$
-- statement:
--   A relative (multiplicative) lower-tail bound for the empirical error of a fixed hypothesis.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S=(x_1,\dots,x_m)\sim D^m$ with $m\ge1$, let $\widehat R_S(h)=\frac1m\sum_{i=1}^m 1\{h(x_i)\ne c(x_i)\}$. Then for every $\gamma\ge0$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\Big[\widehat R_S(h)\le(1-\gamma)\,R(h)\Big]\le\exp\Big(-\frac{m\,R(h)\,\gamma^2}{2}\Big).$$
--
--   Unlike Hoeffding's inequality, the exponent scales with $R(h)$ itself. So when the true error is small, the empirical (hold-out or validation) error underestimates it by a constant factor only with probability $e^{-\Omega(mR(h))}$. This is the multiplicative Chernoff bound of Appendix D, specialised to the validation error used in Section 4.4.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (multiplicative Chernoff bounds, lower tail); applied to the validation error of Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Multiplicative Chernoff lower tail for the hold-out (empirical) error of a fixed hypothesis
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Appendix D,
multiplicative Chernoff bounds; used for validation errors in Section 4.5):
for `γ ≥ 0`, `P[R̂_S(h) ≤ (1 − γ) R(h)] ≤ exp(−m R(h) γ² / 2)`. -/
theorem holdout_error_multiplicative_chernoff_lower {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h ≤ (1 - γ) * GeneralizationError D c h}).toReal ≤
      Real.exp (-(m * GeneralizationError D c h * γ ^ 2 / 2)) := by sorry

end FoundationsML.ModelSelection
