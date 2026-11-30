-- Prove2me | Theorems.hex_d6.hex_88.Thm_FoundationsML_ModelSelection_square_loss_excess_risk_regression_identity
-- name    : FoundationsML.ModelSelection.square_loss_excess_risk_regression_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:51:02.761129+00:00
-- url     : https://prove2.me/theorems/d6885efe-265a-51bd-b2cd-536c192153c4
-- title:
--   Square loss: $\mathcal L_\Phi(h)-\mathcal L^*_\Phi=\mathbb E[(h-(2\eta-1))^2]$
-- statement:
--   An exact formula for the excess square-loss risk, for $\Phi(u)=(1+u)^2$ (Exercise 4.2, $s=2$, $c=\frac12$).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $h$ be a measurable scoring function whose loss
--   $$L_\Phi(x,h(x))=\eta(x)(1-h(x))^2+(1-\eta(x))(1+h(x))^2$$
--   is integrable. Then
--   $$\mathcal L_\Phi(h)-\mathbb E_x\big[4\eta(x)(1-\eta(x))\big]=\mathbb E_x\Big[\big(h(x)-(2\eta(x)-1)\big)^2\Big].$$
--
--   The function $2\eta-1=\mathbb E[y\mid x]$ is the regression function of the label $y\in\{-1,+1\}$, and $\mathbb E[4\eta(1-\eta)]$ is the optimal square-loss risk $\mathcal L^*_\Phi$. The identity shows that the excess square-loss risk is the squared $L^2(D_{\mathcal X})$ distance from $h$ to the regression function. Combined with Theorem 4.7, it yields $R(h)-R^*\le\|h-(2\eta-1)\|_{L^2}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and Exercise 4.2 (p. 78), squared loss Phi(u) = (1 + u)^2

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Square loss in Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Theorem 4.7, p. 76, Exercise 4.2, p. 78): for `Φ(u) = (1 + u)²` the excess
Φ-risk is exactly the mean squared distance `E[(h − (2η − 1))²]` to the regression function
`2η − 1`, where `L*_Φ = E[4η(1 − η)]`. -/
theorem square_loss_excess_risk_regression_identity {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => (1 + t) ^ 2) x (h x)) DX) :
    ExpectedPhiLoss DX η (fun t => (1 + t) ^ 2) h - ∫ x, 4 * η x * (1 - η x) ∂DX =
      ∫ x, (h x - (2 * η x - 1)) ^ 2 ∂DX := by sorry

end FoundationsML.ModelSelection
