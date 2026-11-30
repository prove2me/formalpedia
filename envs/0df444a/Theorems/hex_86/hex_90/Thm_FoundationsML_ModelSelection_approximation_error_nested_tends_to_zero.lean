-- Prove2me | Theorems.hex_86.hex_90.Thm_FoundationsML_ModelSelection_approximation_error_nested_tends_to_zero
-- name    : FoundationsML.ModelSelection.approximation_error_nested_tends_to_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:23:21.763243+00:00
-- url     : https://prove2.me/theorems/86902e1b-95d2-5a20-89f5-cac0829ae391
-- title:
--   Approximation error $\inf_{H_k}R-R^*$ of a nested rich family is non-increasing and tends to $0$
-- statement:
--   Richer hypothesis sets have smaller approximation error, and a rich enough nested family drives it to zero (Section 4.1).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability $\eta(x)=\Pr[y=+1\mid x]$. For a scoring function $h$ let $R(h)$ be the classification error of $\operatorname{sgn}h$, and $R^*=R(h^*)$ the Bayes error, where $h^*=\eta-\frac12$. Let $H_0\subseteq H_1\subseteq\cdots$ be nested sets of measurable scoring functions with $H_0\neq\emptyset$. Assume the union is rich enough: for every $\varepsilon>0$ some $h\in\bigcup_kH_k$ has $R(h)<R^*+\varepsilon$. Then the approximation errors
--   $$a_k=\inf_{h\in H_k}R(h)-R^*$$
--   satisfy:
--
--   1. $a_k\ge0$ for all $k$;
--   2. $a_{k+1}\le a_k$, i.e. $(a_k)$ is non-increasing;
--   3. $a_k\to0$ as $k\to\infty$.
--
--   This formalizes the discussion of the decomposition (4.1): the approximation error "measures how well the Bayes error can be approximated using $H$" and "for a more complex or richer hypothesis $H$ … tends to be smaller". For a family $H=\bigcup_\gamma H_\gamma$ rich enough to approach the Bayes error, as in Figure 4.2, it vanishes in the limit. This leaves the estimation error as the quantity that model selection must control.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.1, decomposition (4.1) and discussion of the approximation error (pp. 61-63, Figures 4.1-4.2)

import Mathlib
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

open MeasureTheory Filter Topology

namespace FoundationsML.ModelSelection

/-- Approximation error of a nested family (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.1, eq. (4.1) and pp. 61–63): for nested measurable classes
`H_0 ⊆ H_1 ⊆ ⋯` whose union approaches the Bayes error, the approximation error
`inf_{h ∈ H_k} R(h) − R*` is nonnegative, non-increasing in `k`, and tends to `0`. -/
theorem approximation_error_nested_tends_to_zero {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (Hk : ℕ → Set (X → ℝ)) (hNested : ∀ k, Hk k ⊆ Hk (k + 1)) (hne : (Hk 0).Nonempty)
    (hmeas : ∀ k, ∀ g ∈ Hk k, Measurable g)
    (hdense : ∀ ε > 0, ∃ k, ∃ h ∈ Hk k,
      ScoringRisk DX η h < ScoringRisk DX η (BayesScore η) + ε) :
    Antitone (fun k => sInf (ScoringRisk DX η '' Hk k) - ScoringRisk DX η (BayesScore η)) ∧
      (∀ k, 0 ≤ sInf (ScoringRisk DX η '' Hk k) - ScoringRisk DX η (BayesScore η)) ∧
      Tendsto (fun k => sInf (ScoringRisk DX η '' Hk k) - ScoringRisk DX η (BayesScore η))
        atTop (𝓝 0) := by sorry

end FoundationsML.ModelSelection
