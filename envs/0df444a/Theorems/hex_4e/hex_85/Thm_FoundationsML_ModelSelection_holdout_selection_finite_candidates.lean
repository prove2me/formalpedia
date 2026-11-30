-- Prove2me | Theorems.hex_4e.hex_85.Thm_FoundationsML_ModelSelection_holdout_selection_finite_candidates
-- name    : FoundationsML.ModelSelection.holdout_selection_finite_candidates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:21.931558+00:00
-- url     : https://prove2.me/theorems/4e85d918-9081-55b5-8e6d-6b6de27e461a
-- title:
--   Hold-out selection among $K$ candidates: $\mathbb P[R(g_{\hat\jmath})\ge R(g_{j_0})+\varepsilon]\le Ke^{-m\varepsilon^2/2}$
-- statement:
--   Hold-out (validation-sample) selection among finitely many fixed candidates is nearly as good as the best candidate.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets $\{g_j\ne c\}$, fixed independently of the validation sample. Let $S\sim D^m$ with $m\ge1$, and let $\hat\jmath(S)$ be any index minimizing the validation error, $\widehat R_S(g_{\hat\jmath(S)})\le\widehat R_S(g_j)$ for all $j$, as in the cross-validation rule (4.7). Then for every candidate $j_0$ and every $\varepsilon>0$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\Big[R\big(g_{\hat\jmath(S)}\big)\ge R(g_{j_0})+\varepsilon\Big]\le K\,e^{-m\varepsilon^2/2}.$$
--
--   Taking $j_0$ to be the best candidate, the selected hypothesis has excess error below $\varepsilon$ with probability at least $1-Ke^{-m\varepsilon^2/2}$. Equivalently, with probability at least $1-\delta$, the excess error is at most $\sqrt{2\log(K/\delta)/m}$. This is the finite-candidate version of the selection step in Section 4.4.
--
--   **Formalization Note.** The selector $\hat\jmath$ need not be measurable; the probability of the event is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation selection rule, Eq. 4.7), pp. 68-69; Hoeffding's inequality (Theorem D.2) and the union bound

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Hold-out selection among finitely many candidates (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4, Eq. (4.7), pp. 68–69): if
`sel S` minimizes the validation error over `g 0, …, g (K−1)`, then for any reference candidate
`j₀` and `ε > 0`, `P[R(g (sel S)) ≥ R(g j₀) + ε] ≤ K · exp(−m ε² / 2)`. -/
theorem holdout_selection_finite_candidates {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (j₀ : Fin K) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c (g j₀) + ε ≤ GeneralizationError D c (g (sel S))}).toReal ≤
      K * Real.exp (-(m * ε ^ 2 / 2)) := by sorry

end FoundationsML.ModelSelection
