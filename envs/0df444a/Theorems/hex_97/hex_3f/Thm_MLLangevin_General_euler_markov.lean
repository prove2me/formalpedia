-- Prove2me | Theorems.hex_97.hex_3f.Thm_MLLangevin_General_euler_markov
-- name    : MLLangevin.General.euler_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:29.73223+00:00
-- url     : https://prove2.me/theorems/973f1e77-2073-5bc3-bed0-9ecae521ad23
-- title:
--   Markov property of the Euler scheme: $\mathbb E[Z\,F(\bar X_{(k+m)\gamma})]=\mathbb E[Z\,\varphi(\bar X_{k\gamma})]$
-- statement:
--   Let $W$ be a standard $d$-dimensional Brownian motion on $(\Omega,\mathcal F,P)$, let $b:\mathbb R^d\to\mathbb R^d$ and $\sigma:\mathbb R^d\to\mathcal L(\mathbb R^d)$ be continuous, let $\gamma\ge0$, $x\in\mathbb R^d$, and denote by $\bar X^{\gamma,y}_{n\gamma}$ the Euler scheme
--
--   $$\bar X^{\gamma,y}_0=y,\qquad \bar X^{\gamma,y}_{(n+1)\gamma}=\bar X^{\gamma,y}_{n\gamma}+\gamma\, b(\bar X^{\gamma,y}_{n\gamma})+\sigma(\bar X^{\gamma,y}_{n\gamma})\big(W_{(n+1)\gamma}-W_{n\gamma}\big).$$
--
--   Fix $k,m\in\mathbb N$, let $Z$ be a real random variable which is measurable with respect to the past $\mathcal F_{k\gamma}=\sigma(W_t,\ 0\le t\le k\gamma)$, and let $F:\mathbb R^d\to\mathbb R$ be measurable with $Z\,F(\bar X^{\gamma,x}_{(k+m)\gamma})$ integrable. Set
--
--   $$\varphi(y)=\mathbb E\big[F(\bar X^{\gamma,y}_{m\gamma})\big],\qquad y\in\mathbb R^d .$$
--
--   Then $Z\,\varphi(\bar X^{\gamma,x}_{k\gamma})$ is integrable and
--
--   $$\mathbb E\big[Z\,F(\bar X^{\gamma,x}_{(k+m)\gamma})\big]=\mathbb E\big[Z\,\varphi(\bar X^{\gamma,x}_{k\gamma})\big].$$
--
--   This is the Markov property of the scheme, $\mathbb E[F(\bar X_{(k+m)\gamma})\mid\mathcal F_{k\gamma}]=\varphi(\bar X_{k\gamma})$, in integrated form; it is the identity used on p. 24 of Egéa–Panloup to control covariances of the occupation measure through the exponential convergence assumption $(\mathbf H_1)$.
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, p. 24, proof of Lemma 3.2: 'we deduce from the Markov property that E[G_s | F_{u_γ}] = ...', with φ as in (36).

import Mathlib
import Definitions.hex_48.hex_0d.Def_MLLangevin_General_EulerChain

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MLLangevin.General

theorem euler_markov {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Rd d} (hW : EthierKurtz.IsStandardBrownian P W)
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {γ : ℝ} (hγ : 0 ≤ γ) (x : Rd d) (k m : ℕ) {Z : Ω → ℝ}
    (hZ : Measurable[MeasurableSpace.comap
      (fun ω (t : Set.Iic (Real.toNNReal ((k : ℝ) * γ))) => W t ω) inferInstance] Z)
    {F : Rd d → ℝ} (hF : Measurable F)
    (hint : Integrable (fun ω => Z ω * F (eulerChain b σ γ x W (k + m) ω)) P) :
    Integrable (fun ω => Z ω * ∫ ω', F (eulerChain b σ γ (eulerChain b σ γ x W k ω) W m ω') ∂P) P ∧
      ∫ ω, Z ω * F (eulerChain b σ γ x W (k + m) ω) ∂P
        = ∫ ω, Z ω * ∫ ω', F (eulerChain b σ γ (eulerChain b σ γ x W k ω) W m ω') ∂P ∂P := by sorry

end MLLangevin.General
