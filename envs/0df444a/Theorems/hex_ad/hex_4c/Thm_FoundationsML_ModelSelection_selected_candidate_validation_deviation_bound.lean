-- Prove2me | Theorems.hex_ad.hex_4c.Thm_FoundationsML_ModelSelection_selected_candidate_validation_deviation_bound
-- name    : FoundationsML.ModelSelection.selected_candidate_validation_deviation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:18:22.663575+00:00
-- url     : https://prove2.me/theorems/ad4c440c-7ddc-5571-9b3d-bd2cf8b7260a
-- title:
--   Validation error of a selected candidate: $\mathbb P[|\widehat R_S(g_{\hat\jmath})-R(g_{\hat\jmath})|\ge\varepsilon]\le2Ke^{-2m\varepsilon^2}$
-- statement:
--   The validation error of a candidate chosen using the validation sample itself is accurate up to a $\log K$ price.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)\in\{0,\dots,K-1\}$ be any data-dependent choice of index, for instance the minimizer of the validation error in the cross-validation rule (4.7). Then for every $\varepsilon\ge0$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\Big[\big|\widehat R_S(g_{\hat\jmath(S)})-R(g_{\hat\jmath(S)})\big|\ge\varepsilon\Big]\le2K\,e^{-2m\varepsilon^2}.$$
--   Equivalently, with probability at least $1-\delta$, $|\widehat R_S(g_{\hat\jmath})-R(g_{\hat\jmath})|\le\sqrt{\log(2K/\delta)/(2m)}$.
--
--   This is the finite-candidate form of the union-bound step in Proposition 4.3, where the candidates are indexed by $k$ and weighted by $1/k^2$. Compared with evaluation on an independent test sample (`test_sample_evaluation_bound`), reusing the validation sample costs the factor $K$.
--
--   **Formalization Note.** No measurability of the selector is assumed; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, Eq. 4.7; union bound in the proof of Proposition 4.3), pp. 68-69; Hoeffding's inequality (Theorem D.2)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Reliability of the validation error of a data-selected candidate (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4): for `K` fixed
hypotheses, any (possibly non-measurable) selector `sel` and `ε ≥ 0`,
`P[|R̂_S(g_sel) − R(g_sel)| ≥ ε] ≤ 2K exp(−2mε²)`. -/
theorem selected_candidate_validation_deviation_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c (g (sel S)) - GeneralizationError D c (g (sel S))|}).toReal ≤
      2 * K * Real.exp (-2 * m * ε ^ 2) := by sorry

end FoundationsML.ModelSelection
