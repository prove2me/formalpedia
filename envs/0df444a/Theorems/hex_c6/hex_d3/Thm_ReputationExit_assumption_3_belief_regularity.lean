-- Prove2me | Theorems.hex_c6.hex_d3.Thm_ReputationExit_assumption_3_belief_regularity
-- name    : ReputationExit.assumption_3_belief_regularity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:55:30.828681+00:00
-- url     : https://prove2.me/theorems/c6d3ba95-9d69-5423-8dfc-76dd83c37bad
-- title:
--   Assumption 3: positivity and differentiability of beliefs from the primitives
-- statement:
--   The paragraph after Assumption 3 in Luo, *Reputation in the Shadow of Exit* (p. 20), states: "Assumption 3 also guarantees $F_x$ admits a strictly positive density and that $F_x(x\mid\theta)$ is decreasing in the realized state; moreover, $F_\theta(\cdot\mid x)$ and $F_x(\cdot\mid x)$ are differentiable as the noise term is additive." This theorem proves these claims using only part (1) of Assumption 3.
--
--   **Setting.** Let $q$ be the noise density and $p$ the prior density, and assume:
--
--   - both are continuous, strictly positive and integrable;
--   - $q$ is bounded.
--
--   Fix $\varsigma>0$. Signals are $x=\theta+\varsigma e$. Write $\pi(\theta\mid x)\propto p(\theta)q\big((x-\theta)/\varsigma\big)$ for the posterior density, $F_\theta(\theta\mid x)=\int_{-\infty}^\theta\pi(t\mid x)\,dt$ for its distribution function, and
--   $$s(a\mid x)=\int\frac1\varsigma q\Big(\frac{a-\theta}\varsigma\Big)\pi(\theta\mid x)\,d\theta$$
--   for the density of another dissident's signal given $x$, with distribution function $F_x(a\mid x)=\int_{-\infty}^a s(t\mid x)\,dt$.
--
--   **Statement.**
--
--   1. The unconditional signal density $\int p(\theta)\,q\big((x-\theta)/\varsigma\big)/\varsigma\,d\theta$ is strictly positive at every $x$.
--   2. For every $x$, the conditional distribution function $F_x(x\mid\theta)=\int_{-\infty}^{x}q\big((t-\theta)/\varsigma\big)/\varsigma\,dt$ of the signal is decreasing in $\theta$.
--   3. The posterior density $\pi(\theta\mid x)$ is strictly positive, and $\frac{\partial}{\partial\theta}F_\theta(\theta\mid x)=\pi(\theta\mid x)$ for all $x,\theta$.
--   4. The second-order density $s(a\mid x)$ is strictly positive, and $\frac{\partial}{\partial a}F_x(a\mid x)=s(a\mid x)$ for all $x,a$.
--
--   So the positivity requirements in parts (2) and (3) of Assumption 3, and the differentiability of the belief distribution functions, are automatic consequences of part (1). Part (2) of Assumption 3 additionally requires the *densities* to be differentiable, which is a genuine smoothness condition. Together with [the second-order monotonicity result](p2m:theorem/3909b2f7-e874-5f2a-9ef0-dace056ddb19), this isolates what Assumption 3 really adds beyond part (1): differentiable belief densities and first-order monotonicity.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, paragraph following Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, p. 20, the paragraph after Assumption 3: the signal has a strictly positive density, F_x(x|θ) is decreasing in θ, and the belief distributions F_θ(·|x), F_x(·|x) are differentiable with strictly positive densities, using only part (1) of Assumption 3. -/
theorem assumption_3_belief_regularity (G : RegimeGame) (ς : ℝ) (hς : 0 < ς)
    (hqc : Continuous G.q) (hpc : Continuous G.p) (hq : ∀ x, 0 < G.q x) (hp : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hqi : Integrable G.q) (hpi : Integrable G.p) :
    (∀ x, 0 < G.signalDensity ς x) ∧
    (∀ x, Antitone (fun θ => ∫ t in Set.Iic x, G.q ((t - θ) / ς) / ς)) ∧
    (∀ x θ, 0 < G.postDensity ς x θ) ∧
    (∀ x θ, HasDerivAt (fun u => G.condCdfTheta ς x u) (G.postDensity ς x θ) θ) ∧
    (∀ x a, 0 < G.secondDensity ς x a) ∧
    (∀ x a, HasDerivAt (fun u => G.condCdfSignal ς x u) (G.secondDensity ς x a) a) := by sorry

end ReputationExit
