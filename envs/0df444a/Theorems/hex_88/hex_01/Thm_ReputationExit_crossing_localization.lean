-- Prove2me | Theorems.hex_88.hex_01.Thm_ReputationExit_crossing_localization
-- name    : ReputationExit.crossing_localization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:06:04.722269+00:00
-- url     : https://prove2.me/theorems/8801c348-3de7-5491-80c0-ed80bd041f63
-- title:
--   Small-noise localization of the cutoff-gain crossing
-- statement:
--   This is the localization step in the proof of Theorem 2 (Section 5, p. 36): in the small-noise limit, the cutoff gain changes sign only near the risk-dominant threshold $\theta_c = \frac{1}{1+c}$.
--
--   Consider the regime-change game with prior density $p$ on states $\theta \in \mathbb R$ and noise density $q$. A short-run player observes the signal $x = \theta + \varsigma\varepsilon$, where $\varepsilon \sim q$ and $\varsigma > 0$ is the noise level. For a cutoff $y$, write
--   $$\Phi_\varsigma(c,y) = \operatorname{gain}_\varsigma\big(c, \text{cutoff}(y), y\big)$$
--   for the expected net gain from attacking at signal $y$ when the attack cost is $c$ and every other player attacks exactly when the signal is below $y$.
--
--   Assume that:
--
--   1. $p$ and $q$ are continuous, strictly positive, bounded and integrable;
--   2. $\int q = 1$;
--   3. $c > 0$ and $\delta > 0$.
--
--   Then there is $\varsigma_0 > 0$ such that, for every $\varsigma \in (0,\varsigma_0)$ at which Assumption 3 holds,
--   $$\Phi_\varsigma(c,y) > 0 \quad\text{for all } y \le \tfrac{1}{1+c} - \delta, \qquad \Phi_\varsigma(c,y) < 0 \quad\text{for all } y \ge \tfrac{1}{1+c} + \delta.$$
--
--   So every crossing point of $\Phi_\varsigma(c,\cdot)$, and hence every equilibrium cutoff, lies in $\big(\tfrac{1}{1+c}-\delta, \tfrac{1}{1+c}+\delta\big)$ once the noise is small. This combines three facts:
--
--   - the Laplacian property: the critical state $\hat\theta$ is approximately uniformly distributed given the signal $y$;
--   - convergence of the critical-state map $\hat\theta_\varsigma(y)$ to $\operatorname{clamp}(y,0,1)$;
--   - dominance outside $[0,1]$.
--
--   **Formalization Note** The cutoff gain is `G.gain ς c (RegimeGame.cutoff y).1 y`. The bound holds uniformly in $y$ on each half-line.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Section 5, proof of Theorem 2, p. 36 (Laplacian step: crossing of Φ near θ_c = 1/(1+c))

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem crossing_localization (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      (∀ y, y ≤ 1 / (1 + c) - δ → 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, 1 / (1 + c) + δ ≤ y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by sorry
