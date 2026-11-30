-- Prove2me | Theorems.hex_96.hex_55.Thm_FoundationsML_ModelSelection_exp_excess_risk_ge_probability_estimation_error
-- name    : FoundationsML.ModelSelection.exp_excess_risk_ge_probability_estimation_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:35:59.852363+00:00
-- url     : https://prove2.me/theorems/9655802c-6caa-5e70-8d01-a9b8063f04b4
-- title:
--   Exponential loss: $\mathbb E[(\eta-\sigma(2h))^2]\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$
-- statement:
--   The excess exponential risk controls how well the boosting score estimates the conditional probability $\eta$.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $\Phi(u)=e^u$ be the exponential loss, and $h$ a measurable scoring function with integrable exponential loss. The minimizer of the pointwise exponential risk is $h^*_\Phi=\frac12\log\frac{\eta}{1-\eta}$, so a score $h$ induces the probability estimate
--   $$\sigma(2h(x))=\frac{1}{1+e^{-2h(x)}} .$$
--   With $\mathcal L^*_\Phi=\mathbb E[2\sqrt{\eta(1-\eta)}]$,
--   $$\mathbb E_x\Big[\big(\eta(x)-\sigma(2h(x))\big)^2\Big]\ \le\ \mathcal L_\Phi(h)-\mathbb E_x\Big[2\sqrt{\eta(x)(1-\eta(x))}\Big].$$
--
--   Thus a score with small excess exponential risk, such as the output of AdaBoost, yields an accurate $L^2$ estimate $\sigma(2h)$ of $\eta$. This is the exponential-loss counterpart of `logistic_excess_risk_ge_probability_estimation_error`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and exponential loss with s = 2 (p. 77)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exponential loss in Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Theorem 4.7, pp. 76–77): the excess exponential risk of `h` dominates the
mean squared error of the induced probability estimate `σ(2h) = 1/(1 + e^{−2h})`:
`E[(η − σ(2h))²] ≤ L_exp(h) − E[2√(η(1 − η))]`. -/
theorem exp_excess_risk_ge_probability_estimation_error {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    ∫ x, (η x - 1 / (1 + Real.exp (-(2 * h x)))) ^ 2 ∂DX ≤
      ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX := by sorry

end FoundationsML.ModelSelection
