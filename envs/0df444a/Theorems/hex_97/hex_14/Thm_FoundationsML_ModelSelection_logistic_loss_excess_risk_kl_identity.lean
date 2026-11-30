-- Prove2me | Theorems.hex_97.hex_14.Thm_FoundationsML_ModelSelection_logistic_loss_excess_risk_kl_identity
-- name    : FoundationsML.ModelSelection.logistic_loss_excess_risk_kl_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:02:38.678138+00:00
-- url     : https://prove2.me/theorems/97140e3d-4a4a-5b03-bd0a-6be9c9219991
-- title:
--   Logistic loss: $\mathcal L_\Phi(h)-\mathcal L^*_\Phi=\mathbb E[\mathrm{KL}(\mathrm{Ber}(\eta)\,\|\,\mathrm{Ber}(\sigma(h)))]$
-- statement:
--   An exact formula for the excess logistic risk as an expected Kullback–Leibler divergence, for the logistic loss $\Phi(u)=\log_2(1+e^u)$ of Theorem 4.7 ($s=2$, $c=1/\sqrt2$).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $h$ be a measurable scoring function with integrable logistic loss. Write
--   $$H_2(\eta)=-\eta\log_2\eta-(1-\eta)\log_2(1-\eta)$$
--   for the binary entropy, which is the optimal pointwise logistic risk, with $0\log0=0$. Then
--   $$\mathcal L_\Phi(h)-\mathbb E_x\big[H_2(\eta(x))\big]=\mathbb E_x\Big[\eta\log_2\big(\eta\,(1+e^{-h})\big)+(1-\eta)\log_2\big((1-\eta)(1+e^{h})\big)\Big].$$
--
--   With $p(x)=\sigma(h(x))=1/(1+e^{-h(x)})$, the integrand equals
--   $$\eta\log_2\frac{\eta}{p}+(1-\eta)\log_2\frac{1-\eta}{1-p}=\mathrm{KL}\big(\mathrm{Ber}(\eta)\,\|\,\mathrm{Ber}(p)\big).$$
--   This is the Kullback–Leibler divergence between the true label distribution and the one predicted by the logistic model. So the excess logistic risk is the expected KL divergence. Pinsker's inequality $\mathrm{KL}\ge\frac{2}{\ln2}(\eta-p)^2$ (in bits) connects this to Zhang's condition with $s=2$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and logistic loss with s = 2, c = 1/sqrt 2 (p. 77)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Logistic loss in Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Theorem 4.7, pp. 76–77): for `Φ(u) = log₂(1 + e^u)` the excess Φ-risk
equals the expected binary Kullback–Leibler divergence (in bits) between `η(x)` and the model
probability `σ(h(x)) = 1/(1 + e^{−h(x)})`:
`E[η log₂(η(1 + e^{−h})) + (1 − η) log₂((1 − η)(1 + e^{h}))]`. -/
theorem logistic_loss_excess_risk_kl_identity {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX =
      ∫ x, (η x * Real.logb 2 (η x * (1 + Real.exp (-h x))) +
        (1 - η x) * Real.logb 2 ((1 - η x) * (1 + Real.exp (h x)))) ∂DX := by sorry

end FoundationsML.ModelSelection
