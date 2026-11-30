-- Prove2me | Theorems.hex_54.hex_a8.Thm_FoundationsML_ModelSelection_holdout_selection_expected_error_sandwich
-- name    : FoundationsML.ModelSelection.holdout_selection_expected_error_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:24:22.574988+00:00
-- url     : https://prove2.me/theorems/54a856f6-3eda-5a25-90a1-9c672933370d
-- title:
--   Exercise 4.1 for validation selection: $\mathbb E[\widehat R_S(g_{\hat\jmath})]\le\min_jR(g_j)\le\mathbb E[R(g_{\hat\jmath})]\le\min_jR(g_j)+\sqrt{\log K/(2m)}$
-- statement:
--   Exercise 4.1 for model selection on a validation sample, with the gap quantified.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target, and $g_0,\dots,g_{K-1}$, $K\ge1$, hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)$ be a measurable selector minimizing the validation error, $\widehat R_S(g_{\hat\jmath(S)})\le\widehat R_S(g_j)$ for all $j$. Then
--   $$\mathop{\mathbb E}_{S}\Big[\widehat R_S\big(g_{\hat\jmath(S)}\big)\Big]\ \le\ \min_{j<K}R(g_j)\ \le\ \mathop{\mathbb E}_{S}\Big[R\big(g_{\hat\jmath(S)}\big)\Big]\ \le\ \min_{j<K}R(g_j)+\sqrt{\frac{\log K}{2m}} .$$
--
--   The first two inequalities are the analogue of (4.13) in Exercise 4.1, with $H=\{g_0,\dots,g_{K-1}\}$ and the empirical risk minimizer computed on the validation sample. The validation error of the selected model is optimistic, while its true error is pessimistic relative to the best candidate. The third inequality shows that, for finitely many candidates, the true error exceeds the best one by at most $\sqrt{\log K/(2m)}$ in expectation.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Exercise 4.1, Eq. (4.13), p. 78; Sections 4.4-4.5 (selection by validation error, Eq. 4.7)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The sandwich (4.13) of Exercise 4.1 (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, p. 78) for selection by validation error among `K` fixed
candidates, with a quantitative upper end: for a measurable minimizer `sel`,
`E[R̂_S(g_sel)] ≤ min_j R(g_j) ≤ E[R(g_sel)] ≤ min_j R(g_j) + sqrt(log K / (2m))`. -/
theorem holdout_selection_expected_error_sandwich {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) :
    ∫ S, EmpiricalError S c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
        ⨅ j, GeneralizationError D c (g j) ∧
      ⨅ j, GeneralizationError D c (g j) ≤
        ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ∧
      ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
        (⨅ j, GeneralizationError D c (g j)) + Real.sqrt (Real.log K / (2 * m)) := by sorry

end FoundationsML.ModelSelection
