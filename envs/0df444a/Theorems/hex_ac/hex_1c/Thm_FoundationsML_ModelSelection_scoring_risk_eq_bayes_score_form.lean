-- Prove2me | Theorems.hex_ac.hex_1c.Thm_FoundationsML_ModelSelection_scoring_risk_eq_bayes_score_form
-- name    : FoundationsML.ModelSelection.scoring_risk_eq_bayes_score_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:34:11.173602+00:00
-- url     : https://prove2.me/theorems/ac1c77e4-4aff-51c4-9e77-c4d0afb3de8d
-- title:
--   $R(h)=\mathbb E[2h^*(x)1_{h(x)<0}+(1-\eta(x))]$ (proof of Lemma 4.5)
-- statement:
--   The error of a scoring function rewritten through the Bayes scoring function (proof of Lemma 4.5).
--
--   Let $D_X$ be a measure on a measurable space $X$, $\eta:X\to\mathbb R$ (the conditional label probability $\eta(x)=\mathbb P[y=+1\mid x]$), $h^*(x)=\eta(x)-\frac12$ the Bayes scoring function, and $h:X\to\mathbb R$ a scoring function with error $R(h)=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}\big]$. Then
--   $$R(h)=\mathbb E_{x\sim D_X}\big[2h^*(x)\,1_{h(x)<0}+(1-\eta(x))\big].$$
--
--   This is the first chain of equalities in the proof of Lemma 4.5: writing $1_{h(x)\ge0}=1-1_{h(x)<0}$ isolates the dependence of $R(h)$ on $h$ in the single term $2h^*(x)1_{h(x)<0}$, from which the excess error $R(h)-R(h^*)$ is computed.
--
--   **Formalization Note.** The identity holds pointwise, so it is stated for an arbitrary measure and arbitrary functions (both sides are Bochner integrals; if one integrand is not integrable, neither is the other, and both sides are $0$).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Lemma 4.5, p. 74 (first display: R(h) = E[2h*(x)1_{h(x)<0} + (1 - eta(x))])

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The first identity in the proof of Lemma 4.5 (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 74): with `h*(x) = η(x) − 1/2`,
`R(h) = E_{x∼D_X}[2 h*(x) 1_{h(x)<0} + (1 − η(x))]`. -/
theorem scoring_risk_eq_bayes_score_form {X : Type*} [MeasurableSpace X] (DX : Measure X) (η : X → ℝ) (h : X → ℝ) :
    ScoringRisk DX η h =
      ∫ x, (2 * BayesScore η x * (if h x < 0 then (1 : ℝ) else 0) + (1 - η x)) ∂DX := by sorry

end FoundationsML.ModelSelection
