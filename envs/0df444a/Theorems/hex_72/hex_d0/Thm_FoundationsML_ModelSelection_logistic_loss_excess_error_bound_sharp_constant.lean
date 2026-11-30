-- Prove2me | Theorems.hex_72.hex_d0.Thm_FoundationsML_ModelSelection_logistic_loss_excess_error_bound_sharp_constant
-- name    : FoundationsML.ModelSelection.logistic_loss_excess_error_bound_sharp_constant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:28:54.660128+00:00
-- url     : https://prove2.me/theorems/72d0991e-2f96-5056-928a-fbb6d18a86eb
-- title:
--   Logistic loss: $R(h)-R^*\le\sqrt{2\ln2}\,(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)^{1/2}$
-- statement:
--   Excess-error bound for the logistic loss with the optimal constant $\sqrt{2\ln2}$ (Theorem 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $\Phi(u)=\log_2(1+e^u)$ be the logistic loss, and $h^*_\Phi$ a measurable pointwise minimizer of $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ with integrable loss. Then for every measurable $h$ with integrable $\Phi$-loss,
--   $$R(h)-R^*\le\sqrt{2\ln2}\,\Big(\mathcal L_\Phi(h)-\mathcal L_\Phi(h^*_\Phi)\Big)^{1/2}.$$
--
--   Here $R$ is the classification error of the sign of $h$, and $R^*$ the Bayes error. The book applies Theorem 4.7 with $s=2$, $c=1/\sqrt2$, giving the constant $2c=\sqrt2\approx1.414$. Using the optimal constant $c=\sqrt{\ln2/2}$ for Zhang's condition (`logistic_zhang_constant_sqrt_log_two_half_sharp`) gives $2c=\sqrt{2\ln2}\approx1.177$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and logistic loss s = 2, c = 1/sqrt 2 (p. 77); sharpened constant

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 for the logistic loss with the optimal Zhang constant (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7 and p. 77):
`R(h) − R* ≤ √(2 log 2) · (L_Φ(h) − L*_Φ)^{1/2}` for `Φ(u) = log₂(1 + e^u)`, improving the
constant `√2` obtained from the book's `c = 1/√2`. -/
theorem logistic_loss_excess_error_bound_sharp_constant {X : Type} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt (2 * Real.log 2) * (ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) hΦstar) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection
