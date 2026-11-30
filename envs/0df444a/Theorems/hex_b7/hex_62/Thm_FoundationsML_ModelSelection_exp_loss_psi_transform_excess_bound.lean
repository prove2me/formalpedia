-- Prove2me | Theorems.hex_b7.hex_62.Thm_FoundationsML_ModelSelection_exp_loss_psi_transform_excess_bound
-- name    : FoundationsML.ModelSelection.exp_loss_psi_transform_excess_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:34:59.22913+00:00
-- url     : https://prove2.me/theorems/b762db14-b3b4-5e02-ae11-64b873e236ed
-- title:
--   Exponential loss: $1-\sqrt{1-(R(h)-R^*)^2}\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$ (sharper than Theorem 4.7)
-- statement:
--   A sharper excess-error bound for the exponential loss than the one Theorem 4.7 gives.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$, $\eta:\mathcal X\to[0,1]$ a measurable conditional probability, and $h$ a measurable scoring function whose exponential loss $\Phi(u)=e^u$ is integrable. Write $R(h)$ for the classification error of $\operatorname{sgn}h$ and $R^*$ for the Bayes error. Let
--   $$\Delta=\mathcal L_\Phi(h)-\mathcal L_\Phi^*,\qquad \mathcal L_\Phi^*=\mathbb E_x\big[2\sqrt{\eta(x)(1-\eta(x))}\big]$$
--   be the excess exponential risk. Then
--
--   1. **ψ-transform bound.** $$1-\sqrt{1-\big(R(h)-R^*\big)^2}\ \le\ \Delta;$$
--   2. **Explicit form.** If $\Delta\le1$, then $$R(h)-R^*\le\sqrt{\Delta(2-\Delta)} .$$
--
--   Since $1-\sqrt{1-\theta^2}\ge\theta^2/2$, part 1 implies the bound $R(h)-R^*\le\sqrt2\,\Delta^{1/2}$ that Theorem 4.7 gives for the exponential loss ($s=2$, $c=1/\sqrt2$). It is strictly stronger: $\sqrt{\Delta(2-\Delta)}<\sqrt{2\Delta}$ for $0<\Delta\le1$. The function $\psi(\theta)=1-\sqrt{1-\theta^2}$ is the $\psi$-transform of Bartlett, Jordan and McAuliffe (2006) for the exponential loss, which yields the optimal such comparison.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and exponential loss s = 2, c = 1/sqrt 2 (p. 77); psi-transform: Bartlett, Jordan, McAuliffe, Convexity, classification, and risk bounds, JASA 2006, Theorem 1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Sharper form of Theorem 4.7 for the exponential loss (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7 and p. 77; the ψ-transform of
Bartlett, Jordan & McAuliffe 2006): with `Δ = L_exp(h) − ∫ 2√(η(1−η))`,
`1 − √(1 − (R(h) − R*)²) ≤ Δ`, hence `R(h) − R* ≤ √(Δ (2 − Δ))` when `Δ ≤ 1`. -/
theorem exp_loss_psi_transform_excess_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    1 - Real.sqrt (1 - (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) ^ 2) ≤
      ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX ∧
    (ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX ≤ 1 →
      ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
        Real.sqrt ((ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX) *
          (2 - (ExpectedPhiLoss DX η Real.exp h -
            ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX)))) := by sorry

end FoundationsML.ModelSelection
