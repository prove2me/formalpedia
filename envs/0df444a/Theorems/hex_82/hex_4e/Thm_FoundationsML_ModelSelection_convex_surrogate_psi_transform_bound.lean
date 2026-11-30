-- Prove2me | Theorems.hex_82.hex_4e.Thm_FoundationsML_ModelSelection_convex_surrogate_psi_transform_bound
-- name    : FoundationsML.ModelSelection.convex_surrogate_psi_transform_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:09:55.741499+00:00
-- url     : https://prove2.me/theorems/824e3012-164b-530c-9e50-ddd5ee2755b5
-- title:
--   $\psi$-transform form of Theorem 4.7: $\psi(R(h)-R^*)\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$
-- statement:
--   A general comparison theorem between excess classification error and excess surrogate risk, with Theorem 4.7 as a special case.
--
--   Assume the setting of Theorem 4.7:
--
--   - $D_{\mathcal X}$ is a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ is measurable;
--   - $\Phi$ is convex and non-decreasing;
--   - $h^*_\Phi$ is a measurable pointwise minimizer of $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ with integrable loss.
--
--   Let $\psi:\mathbb R\to\mathbb R$ be continuous and convex on $[0,1]$, with $\psi(0)\le0$, and such that for every $x$
--   $$\psi\big(|2\eta(x)-1|\big)\le\Phi(0)-L_\Phi\big(x,h^*_\Phi(x)\big).$$
--   Then for every measurable $h$ with integrable $\Phi$-loss,
--   $$\psi\big(R(h)-R^*\big)\le\mathcal L_\Phi(h)-\mathcal L_\Phi(h^*_\Phi).$$
--
--   Theorem 4.7 is the case $\psi(\theta)=(\theta/(2c))^s$: Zhang's condition $|\eta-\frac12|^s\le c^s(\Phi(0)-L_\Phi(x,h^*_\Phi))$ is exactly the pointwise hypothesis. Other choices give sharper bounds, matching the $\psi$-transform of Bartlett, Jordan and McAuliffe:
--
--   1. $\psi(\theta)=1-\sqrt{1-\theta^2}$ for the exponential loss (`exp_loss_psi_transform_excess_bound`);
--   2. $\psi(\theta)=\frac{(1+\theta)\ln(1+\theta)+(1-\theta)\ln(1-\theta)}{2\ln2}$ for the logistic loss (`logistic_loss_psi_transform_excess_bound`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and its proof (p. 77); P. L. Bartlett, M. I. Jordan, J. D. McAuliffe, Convexity, classification, and risk bounds, JASA 101 (2006), Theorem 1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- General ψ-transform form of Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Theorem 4.7, p. 76; Bartlett, Jordan & McAuliffe 2006, Theorem 1):
if `ψ` is continuous, convex on `[0,1]`, `ψ(0) ≤ 0`, and
`ψ(|2η(x) − 1|) ≤ Φ(0) − L_Φ(x, h*_Φ(x))` for all `x`, then
`ψ(R(h) − R*) ≤ L_Φ(h) − L_Φ(h*_Φ)`. -/
theorem convex_surrogate_psi_transform_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (ψ : ℝ → ℝ) (hψconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ) (hψcont : Continuous ψ)
    (hψ0 : ψ 0 ≤ 0)
    (hψbound : ∀ x, ψ |2 * η x - 1| ≤ Φ 0 - PhiLossPointwise η Φ x (hΦstar x))
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ψ (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) ≤
      ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar := by sorry

end FoundationsML.ModelSelection
