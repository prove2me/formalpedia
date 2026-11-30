-- Prove2me | Theorems.hex_65.hex_e6.Thm_FoundationsML_ModelSelection_bayes_score_optimal
-- name    : FoundationsML.ModelSelection.bayes_score_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:47:10.715056+00:00
-- url     : https://prove2.me/theorems/65e6b32a-8150-4b26-bae5-1d87d4c02457
-- title:
--   Bayes scoring function is optimal: $R^*=\mathbb E[\min(\eta,1-\eta)]\le R(h)$
-- statement:
--   The Bayes scoring function minimizes the classification error (Section 4.7, Eq. (4.9)).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, and let $\eta:X\to[0,1]$ be a measurable function, interpreted as the conditional label probability $\eta(x)=\mathbb P[y=+1\mid x]$. For a scoring function $h:X\to\mathbb R$ predicting $+1$ when $h(x)\ge0$ and $-1$ otherwise, its error is
--   $$R(h)=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}\big].$$
--   Let $h^*(x)=\eta(x)-\tfrac12$ be the Bayes scoring function. Then:
--
--   1. the Bayes error is $$R^*=R(h^*)=\mathbb E_{x\sim D_X}\big[\min\{\eta(x),1-\eta(x)\}\big];$$
--   2. for every measurable $h:X\to\mathbb R$, $$R(h^*)\le R(h).$$
--
--   This justifies the book's statement that the Bayes classifier "can be defined as assigning label $+1$ to $x$ when $\eta(x)\ge\frac12$, $-1$ otherwise", induced by $h^*$; $R^*$ is the benchmark against which the excess error $R(h)-R^*$ of Lemma 4.5 and Theorem 4.7 is measured.
--
--   **Formalization Note.** The error $R(h)$ is the platform definition `ScoringRisk`, the book's derived form of $\mathbb E_{(x,y)\sim D}[1_{f_h(x)\ne y}]$ in terms of $\eta$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7 (Convex surrogate losses), p. 74, paragraph before Lemma 4.5 and Eq. (4.9)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Optimality of the Bayes scoring function (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.7, p. 74, around Eq. (4.9)): the Bayes scoring
function `h*(x) = η(x) − 1/2` has error `R* = E[min(η(x), 1 − η(x))]`, and no measurable scoring
function has smaller error. -/
theorem bayes_score_optimal {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    ScoringRisk DX η (BayesScore η) = ∫ x, min (η x) (1 - η x) ∂DX ∧
      ∀ h : X → ℝ, Measurable h → ScoringRisk DX η (BayesScore η) ≤ ScoringRisk DX η h := by sorry

end FoundationsML.ModelSelection
