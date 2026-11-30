-- Prove2me | Theorems.hex_59.hex_90.Thm_FoundationsML_ModelSelection_hinge_loss_risk_plus_bayes_le
-- name    : FoundationsML.ModelSelection.hinge_loss_risk_plus_bayes_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:35.974226+00:00
-- url     : https://prove2.me/theorems/599057ea-8058-5ddc-8a0e-2b1e9969b368
-- title:
--   Hinge loss: $R^*=\mathbb E[\min(\eta,1-\eta)]$ and $R(h)+R^*\le\mathcal L_{\rm hinge}(h)$
-- statement:
--   For the hinge loss, the classification risk plus the Bayes error is at most the expected hinge loss (Section 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to[0,1]$ be measurable, with $\eta(x)=\mathbb P[y=+1\mid x]$. Let $R(h)$ be the classification risk of a scoring function $h$ and $R^*=R(h^*)$ the Bayes error, where $h^*=\eta-\frac12$. Then:
--
--   1. the Bayes error is $$R^*=\mathbb E_{x\sim D_{\mathcal X}}\big[\min(\eta(x),1-\eta(x))\big];$$
--   2. for every measurable $h$ with integrable hinge loss $\mathcal L_{\rm hinge}(h)=\mathbb E[\eta\max(0,1-h)+(1-\eta)\max(0,1+h)]$, $$R(h)+R^*\ \le\ \mathcal L_{\rm hinge}(h),\qquad\text{equivalently}\qquad R(h)-R^*\le\mathcal L_{\rm hinge}(h)-2R^*.$$
--
--   This is Theorem 4.7 for the hinge loss ($s=1$, $c=\frac12$) with the optimal hinge loss identified as $\mathcal L^*_{\rm hinge}=2R^*$. It shows in particular that the hinge loss upper bounds $R(h)+R^*$, not merely $R(h)$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7: expression of R(h) and the Bayes scoring function (p. 74, Eq. 4.9), Theorem 4.7 and the hinge-loss example (p. 77)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The hinge-loss case of Theorem 4.7 in terms of the Bayes error (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Sections 4.7, pp. 74–77):
`R* = E[min(η, 1 − η)]`, and since `L*_hinge = 2 R*`, every measurable `h` with integrable hinge
loss satisfies `R(h) + R* ≤ L_hinge(h)`, i.e. `R(h) − R* ≤ L_hinge(h) − 2R*`. -/
theorem hinge_loss_risk_plus_bayes_le {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x)) DX) :
    ScoringRisk DX η (BayesScore η) = ∫ x, min (η x) (1 - η x) ∂DX ∧
      ScoringRisk DX η h + ScoringRisk DX η (BayesScore η) ≤
        ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h := by sorry

end FoundationsML.ModelSelection
