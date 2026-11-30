-- Prove2me | Theorems.hex_57.hex_42.Thm_FoundationsML_ModelSelection_holdout_selection_expected_fast_rate
-- name    : FoundationsML.ModelSelection.holdout_selection_expected_fast_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:51:36.653724+00:00
-- url     : https://prove2.me/theorems/574298ce-b6e7-458a-aef4-ee7f82109d86
-- title:
--   Expected fast rate for validation selection: $\mathbb E[R(g_{\hat\jmath})]\le2\min_jR(g_j)+2\log K/m$
-- statement:
--   Selecting by validation error loses at most a factor $2$ in the best true error plus a fast $O(\log K/m)$ term, in expectation.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$, $K\ge1$, hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Write $R(g)=\mathbb P_{x\sim D}[g(x)\ne c(x)]$ and $\widehat R_S(g)$ for the empirical error on $S$. Let $\hat\jmath(S)$ be a measurable selection rule minimizing the validation error, $\widehat R_S(g_{\hat\jmath(S)})\le\widehat R_S(g_j)$ for all $j$. Then
--   $$\mathop{\mathbb E}_{S\sim D^m}\big[R(g_{\hat\jmath(S)})\big]\le2\min_{0\le j<K}R(g_j)+\frac{2\log K}{m}.$$
--
--   Compared with the Hoeffding-based in-expectation guarantee `holdout_selected_expected_error_le`, $\mathbb E[R(g_{\hat\jmath})]\le\min_jR(g_j)+\sqrt{\log K/(2m)}$, the leading constant $2$ buys an additive term of order $\log K/m$ instead of $\sqrt{\log K/m}$. This is the fast rate of the cross-validation procedure of Section 4.4 when the best candidate has small error.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection by validation error), pp. 68-71; exponential-moment (Chernoff) argument of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate oracle inequality in expectation for selecting among `K ≥ 1` candidates by
minimum hold-out (validation) error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.4): for a measurable validation-error minimizer `sel`,
`E[R(g_sel)] ≤ 2 min_j R(g_j) + 2 log K / m`. -/
theorem holdout_selection_expected_fast_rate {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      2 * (⨅ j, GeneralizationError D c (g j)) + 2 * Real.log K / m := by sorry

end FoundationsML.ModelSelection
