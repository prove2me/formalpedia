-- Prove2me | Theorems.hex_8e.hex_55.Thm_FoundationsML_ModelSelection_cv_finite_grid_oracle_inequality
-- name    : FoundationsML.ModelSelection.cv_finite_grid_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:02.927803+00:00
-- url     : https://prove2.me/theorems/8e550845-1e68-5868-b14c-f47487547b1e
-- title:
--   Cross-validation oracle inequality over a finite grid: $R(g_{\hat\jmath})\le\min_jR(g_j)+\sqrt{2\log(K/\delta)/m_2}$
-- statement:
--   An oracle inequality for cross-validation over a finite grid of parameter values.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target. A training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$, are drawn. For each of $K\ge1$ parameter values $\theta_j$, a hypothesis $g_{S_1,j}$ is trained on $S_1$; its disagreement set $\{g_{S_1,j}\ne c\}$ is assumed measurable. Cross-validation returns an index $\hat\jmath(S_1,S_2)$ minimizing the validation error, $\widehat R_{S_2}(g_{S_1,\hat\jmath})\le\widehat R_{S_2}(g_{S_1,j})$ for all $j$ (Eq. 4.7). Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $(S_1,S_2)$,
--   $$R\big(g_{S_1,\hat\jmath}\big)\le\min_{j<K}R\big(g_{S_1,j}\big)+\sqrt{\frac{2\log(K/\delta)}{m_2}}.$$
--
--   The selected parameter is therefore nearly as good as the best parameter on the grid for the given training sample, at a cost that grows only logarithmically with the grid size $K$. This is the guarantee behind the practice described in Section 4.5 of choosing among "a small number of possible values of $\theta$" by validation error.
--
--   **Formalization Note.** Neither the trained candidates nor the selector are assumed measurable in $S_1$. The probability of the (possibly non-measurable) event is Lean's outer measure on the product space, and the bound is established for every $S_1$-section.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Sections 4.4-4.5 (cross-validation selection rule Eq. 4.7, p. 68; model selection over a small number of parameter values, p. 71); Hoeffding's inequality (Theorem D.2) and the union bound

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Cross-validation over a finite parameter grid (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Sections 4.4–4.5, Eq. (4.7), pp. 68–71): candidates
`g S1 j`, `j < K`, are trained on `S1 ∼ D^{m1}` and the one with least error on an independent
validation sample `S2 ∼ D^{m2}` is selected. With probability at least `1 − δ`, the selected
candidate satisfies `R(g S1 ĵ) ≤ R(g S1 j) + sqrt(2 log(K/δ)/m2)` for every `j`. -/
theorem cv_finite_grid_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (m1 m2 : ℕ) (hm2 : 0 < m2)
    (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (sel : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (sel S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ j : Fin K,
          GeneralizationError D c (g p.1 (sel p.1 p.2)) ≤
            GeneralizationError D c (g p.1 j) + Real.sqrt (2 * Real.log (K / δ) / m2)}).toReal := by sorry

end FoundationsML.ModelSelection
