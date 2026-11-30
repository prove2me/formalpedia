-- Prove2me | Theorems.hex_73.hex_59.Thm_FoundationsML_ModelSelection_empirical_error_mean_squared_deviation
-- name    : FoundationsML.ModelSelection.empirical_error_mean_squared_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:06:45.327133+00:00
-- url     : https://prove2.me/theorems/7359a24c-fa98-4f49-8176-5a12fdc558d0
-- title:
--   Variance of a hold-out error estimate: $\mathbb E_S[(\widehat R_S(h)-R(h))^2]=R(h)(1-R(h))/m$
-- statement:
--   The validation error of a fixed hypothesis on a fold of size $m$ has variance $R(h)(1-R(h))/m$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c:\mathcal X\to\mathcal Y$ a target and $h:\mathcal X\to\mathcal Y$ a hypothesis whose disagreement set $\{x: h(x)\ne c(x)\}$ is measurable. Let $S=(x_1,\dots,x_m)\sim D^m$ with $m\ge1$, and write $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$ and $\widehat R_S(h)=\frac1m\sum_{i=1}^m1_{h(x_i)\ne c(x_i)}$. Then
--   $$\mathop{\mathbb E}_{S\sim D^m}\Big[\big(\widehat R_S(h)-R(h)\big)^2\Big]=\frac{R(h)\,\big(1-R(h)\big)}{m}.$$
--
--   Since $\mathbb E_S[\widehat R_S(h)]=R(h)$, the left-hand side is the variance of the hold-out estimate. This quantifies the bias–variance trade-off of $n$-fold cross-validation described in Section 4.5. Each $h_i$ is evaluated on the $i$th fold of size $m_i=m/n$, so for a large number of folds $n$ the per-fold error has the large variance $R(h_i)(1-R(h_i))\,n/m$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.5 (n-fold cross-validation, bias/variance discussion), p. 71; Definitions 2.1-2.2, p. 11

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Bias–variance of a hold-out (fold) error estimate (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.5, p. 71): for a fixed hypothesis `h`
and an i.i.d. fold `S ∼ D^m`, the empirical error is unbiased and its mean squared deviation is
`E_S[(R̂_S(h) − R(h))²] = R(h)(1 − R(h))/m`. -/
theorem empirical_error_mean_squared_deviation {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, (EmpiricalError S c h - GeneralizationError D c h) ^ 2
        ∂(Measure.pi (fun _ : Fin m => D)) =
      GeneralizationError D c h * (1 - GeneralizationError D c h) / m := by sorry

end FoundationsML.ModelSelection
