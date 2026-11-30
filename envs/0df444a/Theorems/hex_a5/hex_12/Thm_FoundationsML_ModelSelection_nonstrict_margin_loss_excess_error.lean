-- Prove2me | Theorems.hex_a5.hex_12.Thm_FoundationsML_ModelSelection_nonstrict_margin_loss_excess_error
-- name    : FoundationsML.ModelSelection.nonstrict_margin_loss_excess_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:21.053419+00:00
-- url     : https://prove2.me/theorems/a512003d-8a89-4841-a603-a552b8576dcd
-- title:
--   Loss $1_{yh(x)\le0}$: Bayes error and excess error (Exercise 4.4)
-- statement:
--   Bayes error and excess error for the loss $1_{yh(x)\le0}$ (Exercise 4.4 (a) and (b)).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$ and $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ measurable. Under the loss $1_{yh(x)\le0}$, a score $h(x)=0$ counts as an error for both labels, so the risk of a measurable $h:X\to\mathbb R$ is
--   $$R(h)=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)\le0}+(1-\eta(x))1_{h(x)\ge0}\big].$$
--   Write $h^*(x)=\eta(x)-\tfrac12$. Then:
--
--   1. (Excess error, part (b).) For every measurable $h$,
--   $$R(h)-\mathbb E\big[\min(\eta,1-\eta)\big]=\mathbb E\Big[2|h^*(x)|\,1_{h(x)h^*(x)<0}+1_{h(x)=0}\big(\tfrac12+|h^*(x)|\big)\Big].$$
--   2. (Bayes classifier, part (a).) There is a measurable $h_0$ with $R(h_0)=\mathbb E[\min(\eta,1-\eta)]$, for instance $h_0(x)=h^*(x)$ when $\eta(x)\ne\tfrac12$ and $h_0(x)=1$ when $\eta(x)=\tfrac12$.
--
--   By item 1 every $h$ has $R(h)\ge\mathbb E[\min(\eta,1-\eta)]$, so $R^*=\mathbb E[\min(\eta,1-\eta)]$ is the Bayes error. The Bayes scoring functions are exactly those that agree in sign with $h^*$ where $h^*\ne0$ and never vanish (almost surely). Compared with Lemma 4.5, the excess error has an extra term on $\{h=0\}$. This term rules out a verbatim counterpart of Theorem 4.7 for this loss: the score $h\equiv0$ has excess error at least $\tfrac12$, while its excess $\Phi$-loss vanishes when $\eta\equiv\tfrac12$.
--
--   **Formalization Note.** The risk is written out as an integral; indicators are real-valued `if … then 1 else 0`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.4 (a)-(b), p. 78 (counterpart of Lemma 4.5 for the loss 1_{yh(x) <= 0})

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exercise 4.4 (a)-(b) (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, p. 78) for the loss `1_{y h(x) ≤ 0}`, whose risk is
`R(h) = E[η 1_{h ≤ 0} + (1 − η) 1_{h ≥ 0}]`: the excess over `E[min(η, 1 − η)]` equals
`E[2|h*| 1_{h h* < 0} + 1_{h = 0} (1/2 + |h*|)]` with `h* = η − 1/2`, and the value
`E[min(η, 1 − η)]` is attained (so it is the Bayes error). -/
theorem nonstrict_margin_loss_excess_error {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ h : X → ℝ, Measurable h →
      (∫ x, (η x * (if h x ≤ 0 then (1 : ℝ) else 0) +
          (1 - η x) * (if 0 ≤ h x then (1 : ℝ) else 0)) ∂DX) -
        ∫ x, min (η x) (1 - η x) ∂DX =
      ∫ x, (2 * |η x - 1 / 2| * (if h x * (η x - 1 / 2) < 0 then (1 : ℝ) else 0) +
          (if h x = 0 then (1 : ℝ) else 0) * (1 / 2 + |η x - 1 / 2|)) ∂DX) ∧
    ∃ h₀ : X → ℝ, Measurable h₀ ∧
      ∫ x, (η x * (if h₀ x ≤ 0 then (1 : ℝ) else 0) +
          (1 - η x) * (if 0 ≤ h₀ x then (1 : ℝ) else 0)) ∂DX =
        ∫ x, min (η x) (1 - η x) ∂DX := by sorry

end FoundationsML.ModelSelection
