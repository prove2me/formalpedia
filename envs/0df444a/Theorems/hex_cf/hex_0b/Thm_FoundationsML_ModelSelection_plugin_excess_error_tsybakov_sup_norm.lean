-- Prove2me | Theorems.hex_cf.hex_0b.Thm_FoundationsML_ModelSelection_plugin_excess_error_tsybakov_sup_norm
-- name    : FoundationsML.ModelSelection.plugin_excess_error_tsybakov_sup_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:44:27.283788+00:00
-- url     : https://prove2.me/theorems/cf0b0c78-46db-5276-bb14-a55672fbdd9a
-- title:
--   Plug-in under Tsybakov noise: $\|h-(2\eta-1)\|_\infty\le\varepsilon\Rightarrow R(h)-R^*\le B\varepsilon^{\kappa+1}$
-- statement:
--   Under Tsybakov's low-noise condition, a uniformly accurate estimate of the regression function yields a plug-in classifier with excess error of order $\varepsilon^{1+\kappa}$.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Assume **Tsybakov's noise condition** with constants $B$ and $\kappa$:
--   $$\mathbb P_{x\sim D_{\mathcal X}}\big(|2\eta(x)-1|\le t\big)\le B\,t^\kappa\qquad\text{for all }t>0 .$$
--   Let $h$ be a measurable scoring function that approximates the regression function $2\eta-1$ uniformly within $\varepsilon>0$:
--   $$|h(x)-(2\eta(x)-1)|\le\varepsilon\qquad\text{for all }x .$$
--   Then the classifier $\operatorname{sgn}h$ satisfies
--   $$R(h)-R^*\le B\,\varepsilon^{\kappa+1}.$$
--
--   Without a noise assumption, the plug-in bound `excess_error_le_l1_distance_to_regression_function` only gives $R(h)-R^*\le\varepsilon$. The extra factor $\varepsilon^\kappa$ comes from the fact that $h$ can disagree with the Bayes classifier only where the margin $|2\eta-1|$ is at most $\varepsilon$. This is the mechanism behind the super-fast rates of plug-in classifiers of Audibert and Tsybakov.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Lemma 4.5 (p. 75); J.-Y. Audibert, A. B. Tsybakov, Fast learning rates for plug-in classifiers, Ann. Statist. 35 (2007), Lemma 3.1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Plug-in classifiers under Tsybakov noise (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Lemma 4.5, p. 75; Audibert & Tsybakov 2007, Lemma 3.1): if
`P(|2η − 1| ≤ t) ≤ B t^κ` for all `t > 0` and `|h − (2η − 1)| ≤ ε` everywhere, then
`R(h) − R* ≤ B ε^{κ+1}`. -/
theorem plugin_excess_error_tsybakov_sup_norm {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (B κ : ℝ) (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h)
    (ε : ℝ) (hε : 0 < ε) (hclose : ∀ x, |h x - (2 * η x - 1)| ≤ ε) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤ B * ε ^ (κ + 1) := by sorry

end FoundationsML.ModelSelection
