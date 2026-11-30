-- Prove2me | Theorems.hex_9f.hex_f3.Thm_FoundationsML_ModelSelection_holdout_selection_expected_one_plus_eps
-- name    : FoundationsML.ModelSelection.holdout_selection_expected_one_plus_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:28:41.72691+00:00
-- url     : https://prove2.me/theorems/9ff3021b-bedc-5a96-8332-e0ed07cb5510
-- title:
--   Hold-out selection in expectation, constant $1+\varepsilon$: $\mathbb E[R(g_{\hat\jmath})]\le(1+\varepsilon)R(g_j)+\frac{(1+\varepsilon)^2\log K}{2\varepsilon m}$
-- statement:
--   An in-expectation oracle inequality for hold-out (validation) selection among finitely many candidates, with multiplicative constant arbitrarily close to $1$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)$ be a measurable index minimizing the validation error, as in the cross-validation rule (4.7). Then for every $\varepsilon>0$ and every $j$,
--   $$\mathbb E_S\big[R(g_{\hat\jmath(S)})\big]\le(1+\varepsilon)\,R(g_j)+\frac{(1+\varepsilon)^2}{2\varepsilon}\cdot\frac{\log K}{m}.$$
--
--   For $\varepsilon=1$ this is the bound $\mathbb E[R(g_{\hat\jmath})]\le2\min_jR(g_j)+\frac{2\log K}m$ (`holdout_selection_expected_fast_rate`). Optimizing over $\varepsilon$ gives
--   $$\mathbb E[R(g_{\hat\jmath})]\le R^\ast+\sqrt{2R^\ast\log K/m}+O(\log K/m),\qquad R^\ast=\min_jR(g_j).$$
--   This refines the $O(\sqrt{\log K/m})$ guarantee of the Hoeffding-based analysis of Section 4.4 when the best candidate has small error. The selection rule itself does not depend on $\varepsilon$.
--
--   **Formalization Note.** Measurability of $\hat\jmath$ is assumed so that $S\mapsto R(g_{\hat\jmath(S)})$ is a random variable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7)), pp. 68-71; exponential-moment (Chernoff) bounds of Appendix D and Jensen's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected oracle inequality with constant `1 + ε` for selecting among `K` fixed candidates by
minimal validation error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, Section 4.4, eq. (4.7)): for every `ε > 0`,
`E[R(g_sel)] ≤ (1+ε) R(g_j) + (1+ε)² log K/(2ε m)` for every `j`. -/
theorem holdout_selection_expected_one_plus_eps {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (ε : ℝ) (hε : 0 < ε) (j : Fin K) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (1 + ε) * GeneralizationError D c (g j) + (1 + ε) ^ 2 * Real.log K / (2 * ε * m) := by sorry

end FoundationsML.ModelSelection
