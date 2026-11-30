-- Prove2me | Theorems.hex_c8.hex_98.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_tsybakov_noise
-- name    : FoundationsML.ModelSelection.convex_surrogate_bound_tsybakov_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:06.56927+00:00
-- url     : https://prove2.me/theorems/c8980c55-673c-5ca8-ae0d-35994ecb71a0
-- title:
--   Theorem 4.7 under Tsybakov noise: $R(h)-R^*\le Bt^{\kappa+1}+(2c)^st^{1-s}(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)$
-- statement:
--   Theorem 4.7 refined under Tsybakov's low-noise condition: a trade-off bound that interpolates between the $1/s$-power rate of Theorem 4.7 and a linear rate.
--
--   Assume the setting of Theorem 4.7:
--
--   - $D_{\mathcal X}$ is a probability distribution and $\eta:\mathcal X\to[0,1]$ is measurable;
--   - $\Phi$ is convex and non-decreasing, and $h^*_\Phi$ is a measurable pointwise minimizer of $L_\Phi(x,\cdot)$ with integrable loss;
--   - for some $s\ge1$ and $c>0$, every $x$ satisfies $|h^*(x)|^s\le c^s(\Phi(0)-L_\Phi(x,h^*_\Phi(x)))$, where $h^*=\eta-\frac12$.
--
--   Assume in addition **Tsybakov's noise condition** with constants $B\ge0$ and $\kappa\ge0$:
--   $$\mathbb P_{x\sim D_{\mathcal X}}\big(|2\eta(x)-1|\le t\big)\le B\,t^{\kappa}\qquad\text{for all }t>0 .$$
--   Then for every measurable $h$ with integrable $\Phi$-loss and every $t>0$,
--   $$R(h)-R^*\le B\,t^{\kappa+1}+(2c)^s\,t^{1-s}\big(\mathcal L_\Phi(h)-\mathcal L_\Phi(h^*_\Phi)\big).$$
--
--   Here $R$ is the classification error of $\operatorname{sgn}h$ and $R^*$ the Bayes error. Choosing $t$ of order $\Delta^{1/(\kappa+s)}$, where $\Delta=\mathcal L_\Phi(h)-\mathcal L_\Phi(h^*_\Phi)$, gives
--   $$R(h)-R^*=O\big(\Delta^{(\kappa+1)/(\kappa+s)}\big).$$
--   For $\kappa=0$ (no assumption, $B=1$) this recovers the rate $\Delta^{1/s}$ of Theorem 4.7. As $\kappa\to\infty$ the exponent tends to $1$, the linear rate obtained under Massart's condition (`convex_surrogate_bound_massart_noise`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76); low-noise refinement as in Bartlett, Jordan, McAuliffe, Convexity, classification, and risk bounds, JASA 2006, Theorem 3 (Tsybakov noise exponent)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 under Tsybakov's low-noise condition (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Theorem 4.7, p. 76; cf. Bartlett, Jordan & McAuliffe 2006,
Theorem 3): if `P(|2η − 1| ≤ t) ≤ B t^κ` for all `t > 0`, then for every `t > 0`
`R(h) − R* ≤ B t^{κ+1} + (2c)^s t^{1−s} (L_Φ(h) − L*_Φ)`. -/
theorem convex_surrogate_bound_tsybakov_noise {X : Type*} [MeasurableSpace X] (DX : Measure X)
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
    ∀ t > 0, ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      B * t ^ (κ + 1) + (2 * c) ^ s * t ^ (1 - s) *
        (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) := by sorry

end FoundationsML.ModelSelection
