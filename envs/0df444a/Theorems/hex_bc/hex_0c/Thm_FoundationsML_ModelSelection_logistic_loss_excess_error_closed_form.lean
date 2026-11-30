-- Prove2me | Theorems.hex_bc.hex_0c.Thm_FoundationsML_ModelSelection_logistic_loss_excess_error_closed_form
-- name    : FoundationsML.ModelSelection.logistic_loss_excess_error_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:11:55.247298+00:00
-- url     : https://prove2.me/theorems/bc0c40c1-4521-5268-a560-3bd6c422ac0e
-- title:
--   Logistic loss: $R(h)-R^*\le\sqrt2\,(\mathcal L_{\log}(h)-\mathbb E[H_2(\eta)])^{1/2}$
-- statement:
--   Excess-error bound for the logistic loss, with the optimal logistic loss equal to the expected binary entropy (Section 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to(0,1)$ be measurable, with $\eta(x)=\mathbb P[y=+1\mid x]$. For the logistic loss $\Phi(u)=\log_2(1+e^u)$, the expected $\Phi$-loss of $h$ is
--   $$\mathcal L_{\log}(h)=\mathbb E_{x\sim D_{\mathcal X}}\big[\eta(x)\log_2(1+e^{-h(x)})+(1-\eta(x))\log_2(1+e^{h(x)})\big].$$
--   Let $H_2(\eta)=-\eta\log_2\eta-(1-\eta)\log_2(1-\eta)$ be the binary entropy. Then for every measurable $h$ with integrable logistic loss,
--   $$R(h)-R^*\ \le\ \sqrt2\,\Big(\mathcal L_{\log}(h)-\mathbb E_{x\sim D_{\mathcal X}}\big[H_2(\eta(x))\big]\Big)^{1/2}.$$
--
--   The book states that the logistic loss satisfies the assumption of Theorem 4.7 with $s=2$ and $c=\frac1{\sqrt2}$, giving $R(h)-R^*\le\sqrt2\,(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)^{1/2}$. Here the optimal logistic loss is explicit. The $\Phi$-Bayes solution $h^*_\Phi(x)=\log\frac{\eta(x)}{1-\eta(x)}$ is measurable, and $\mathcal L^*_\Phi=\mathbb E[H_2(\eta)]$, the conditional entropy of the label given $x$ in bits (see `logistic_phi_loss_pointwise_min`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 and the logistic-loss example (p. 77)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 for the logistic loss with the optimal Φ-loss in closed form (Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 77):
for measurable `η` with values in `(0,1)` and any measurable `h` with integrable logistic loss,
`R(h) − R* ≤ √2 (L_log(h) − E[H₂(η)])^{1/2}`, where `H₂(η) = −η log₂ η − (1 − η) log₂(1 − η)` is
the binary entropy and `L*_log = E[H₂(η)]`. -/
theorem logistic_loss_excess_error_closed_form {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable
      (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt 2 * (ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection
