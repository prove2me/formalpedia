-- Prove2me | Theorems.hex_9f.hex_50.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_tsybakov_noise_rate
-- name    : FoundationsML.ModelSelection.convex_surrogate_bound_tsybakov_noise_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:46:06.441166+00:00
-- url     : https://prove2.me/theorems/9f50170d-14e8-57d0-b88e-aa96c27949e1
-- title:
--   Theorem 4.7 under Tsybakov noise: $R(h)-R^*\le(B+(2c)^s)(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)^{(\kappa+1)/(\kappa+s)}$
-- statement:
--   Theorem 4.7 under Tsybakov's low-noise condition, in rate form: the excess error is at most a constant times the excess surrogate risk raised to the power $(\kappa+1)/(\kappa+s)$.
--
--   Assume the setting of Theorem 4.7:
--
--   - $D_{\mathcal X}$ is a probability distribution and $\eta:\mathcal X\to[0,1]$ is measurable;
--   - $\Phi$ is convex and non-decreasing, and $h^*_\Phi$ is a measurable pointwise minimizer of $L_\Phi(x,\cdot)$ with integrable loss;
--   - for some $s\ge1$ and $c>0$, every $x$ satisfies $|h^*(x)|^s\le c^s(\Phi(0)-L_\Phi(x,h^*_\Phi(x)))$, where $h^*=\eta-\frac12$.
--
--   Assume in addition **Tsybakov's noise condition** with constants $B\ge0$ and $\kappa\ge0$:
--   $$\mathbb P_{x\sim D_{\mathcal X}}\big(|2\eta(x)-1|\le t\big)\le B\,t^{\kappa}\qquad\text{for all }t>0 .$$
--   Then for every measurable $h$ with integrable $\Phi$-loss,
--   $$R(h)-R^*\le\big(B+(2c)^s\big)\,\Big(\mathcal L_\Phi(h)-\mathcal L_\Phi(h^*_\Phi)\Big)^{\frac{\kappa+1}{\kappa+s}} .$$
--
--   Here $R$ is the classification error of $\operatorname{sgn}h$ and $R^*$ the Bayes error. The exponent $(\kappa+1)/(\kappa+s)$ lies in $[1/s,1]$. For $\kappa=0$ it equals the exponent $1/s$ of Theorem 4.7. As the noise exponent $\kappa$ grows it tends to $1$, the linear rate available under Massart's condition. For $s=2$ (exponential, logistic and square losses) the rate is $\Delta^{(\kappa+1)/(\kappa+2)}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76); low-noise rate as in Bartlett, Jordan, McAuliffe, Convexity, classification, and risk bounds, JASA 2006, Theorem 3

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Rate form of Theorem 4.7 under Tsybakov's low-noise condition (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7, p. 76; cf. Bartlett,
Jordan & McAuliffe 2006, Theorem 3): if `P(|2η − 1| ≤ t) ≤ B t^κ` for all `t > 0`, then
`R(h) − R* ≤ (B + (2c)^s) (L_Φ(h) − L*_Φ)^{(κ+1)/(κ+s)}`. -/
theorem convex_surrogate_bound_tsybakov_noise_rate {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (B κ : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      (B + (2 * c) ^ s) *
        (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) ^ ((κ + 1) / (κ + s)) := by sorry

end FoundationsML.ModelSelection
