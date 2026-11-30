-- Prove2me | Theorems.hex_8f.hex_ef.Thm_FoundationsML_ModelSelection_excess_error_decomposition
-- name    : FoundationsML.ModelSelection.excess_error_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:43:23.699298+00:00
-- url     : https://prove2.me/theorems/8fef839e-211d-46df-99bc-a8e83090abb7
-- title:
--   Excess error $=$ estimation $+$ approximation, both $\ge0$ (Eq. 4.1)
-- statement:
--   Decomposition of the excess error into estimation and approximation errors (Section 4.1, Eq. (4.1)).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, and let $\eta:X\to[0,1]$ be measurable, with $\eta(x)=\mathbb P[y=+1\mid x]$. For a scoring function $h:X\to\mathbb R$ (predicting $+1$ iff $h(x)\ge0$) write $R(h)=\mathbb E_{x\sim D_X}[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}]$ for its error, and let $R^*=R(h^*)$ be the Bayes error, with $h^*=\eta-\frac12$. Let $H\subseteq H'$ be sets of measurable scoring functions, $H$ nonempty, and $h\in H$. Then
--   $$R(h)-R^*=\underbrace{\Big(R(h)-\inf_{g\in H}R(g)\Big)}_{\text{estimation}}+\underbrace{\Big(\inf_{g\in H}R(g)-R^*\Big)}_{\text{approximation}},$$
--   and moreover:
--
--   1. the estimation error is nonnegative: $R(h)-\inf_{g\in H}R(g)\ge0$;
--   2. the approximation error is nonnegative: $\inf_{g\in H}R(g)-R^*\ge0$;
--   3. a richer class has a smaller approximation error: $\inf_{g\in H'}R(g)-R^*\le\inf_{g\in H}R(g)-R^*$.
--
--   This is the trade-off underlying model selection in Chapter 4: enlarging the hypothesis set can only reduce the approximation error, while the estimation error must be controlled by generalization bounds.
--
--   **Formalization Note.** Errors are the platform definition `ScoringRisk`; infima are real infima `sInf` of the set of errors, which are bounded below by $R^*$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.1 (Estimation and approximation errors), p. 61, Eq. (4.1) and the following paragraph

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Estimation/approximation decomposition of the excess error, Eq. (4.1) (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.1, p. 61), for scoring
functions with error `R = ScoringRisk DX η` and Bayes error `R* = R(h*)`:
`R(h) − R* = (R(h) − inf_H R) + (inf_H R − R*)`, both terms are nonnegative for `h ∈ H`, and the
approximation error can only decrease when `H` is enlarged to a richer class `H' ⊇ H`. -/
theorem excess_error_decomposition {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (H H' : Set (X → ℝ)) (hH : H.Nonempty) (hsub : H ⊆ H')
    (hmeas : ∀ g ∈ H', Measurable g) (h : X → ℝ) (hh : h ∈ H) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) =
        (ScoringRisk DX η h - sInf (ScoringRisk DX η '' H)) +
          (sInf (ScoringRisk DX η '' H) - ScoringRisk DX η (BayesScore η)) ∧
      0 ≤ ScoringRisk DX η h - sInf (ScoringRisk DX η '' H) ∧
      0 ≤ sInf (ScoringRisk DX η '' H) - ScoringRisk DX η (BayesScore η) ∧
      sInf (ScoringRisk DX η '' H') - ScoringRisk DX η (BayesScore η) ≤
        sInf (ScoringRisk DX η '' H) - ScoringRisk DX η (BayesScore η) := by sorry

end FoundationsML.ModelSelection
