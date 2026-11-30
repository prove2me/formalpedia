-- Prove2me | Theorems.hex_7e.hex_d8.Thm_FoundationsML_ModelSelection_excess_error_identity
-- name    : FoundationsML.ModelSelection.excess_error_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:50.79846+00:00
-- url     : https://prove2.me/theorems/7ed8941f-09ac-4424-8763-e9e03df75cd7
-- title:
--   Excess error via the Bayes scoring function (Lemma 4.5, exact form)
-- statement:
--   The excess error of a scoring function, expressed through the Bayes scoring function (Lemma 4.5, corrected exact form).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, and let $h^*(x)=\eta(x)-\tfrac12$ be the Bayes scoring function. A real-valued scoring function $h$ predicts the label $+1$ at $x$ when $h(x)\ge0$ and $-1$ when $h(x)<0$, so its error is $R(h)=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}\big]$. For every measurable $h:X\to\mathbb R$,
--   $$R(h)-R(h^*)=2\,\mathbb E_{x\sim D_X}\Big[\,|h^*(x)|\;1_{\{h(x)<0\le h^*(x)\}\cup\{h^*(x)<0\le h(x)\}}\Big],$$
--   where the indicator marks the points at which $h$ and $h^*$ predict different labels.
--
--   This is the identity on which the proof of Theorem 4.7 rests. The book states it with the indicator $1_{h(x)h^*(x)\le0}$. That version is false when $h(x)=0<h^*(x)$, where both functions predict $+1$: for instance, with $\eta\equiv1$ and $h\equiv0$ one has $R(h)=R^*=0$, while $2\,\mathbb E[|h^*|1_{hh^*\le0}]=1$. The book's indicator dominates the mismatch indicator, so the book's form holds as an inequality $R(h)-R^*\le2\,\mathbb E[|h^*|1_{hh^*\le0}]$, which is all Theorem 4.7 uses.
--
--   **Formalization Note.** $R(h)$ is `ScoringRisk DX η h` and $h^*$ is `BayesScore η`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Lemma 4.5 and its proof, pp. 74-75 (indicator corrected to the label-mismatch set)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Lemma 4.5 (excess error in terms of the Bayes scoring function; Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 74), in corrected exact form.
With the sign convention `f_h(x) = +1` iff `h(x) ≥ 0`, the excess error is twice the expected
`|h*(x)|` over the points where `h` and `h* = η − 1/2` induce different labels. -/
theorem excess_error_identity {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) =
      2 * ∫ x, |BayesScore η x| *
        (if (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0) then (1 : ℝ) else 0)
        ∂DX := by sorry

end FoundationsML.ModelSelection
