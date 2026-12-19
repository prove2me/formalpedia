-- Prove2me | Theorems.hex_da.hex_9c.Thm_ReputationExit_single_crossing_quantitative
-- name    : ReputationExit.single_crossing_quantitative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:04:09.644993+00:00
-- url     : https://prove2.me/theorems/da9c5865-6f4c-5f1e-8e36-612d80d1c539
-- title:
--   Quantitative single crossing of the cutoff gain (Proposition 5)
-- statement:
--   A quantitative, fixed-noise-level version of the single-crossing property behind Proposition 5 of Luo, *Reputation in the Shadow of Exit* (p. 20).
--
--   **Setting.** Consider the regime game at noise level $\varsigma>0$, and suppose Assumption 3 holds there.
--
--   **Noise.** The noise density $q$ is $C^1$ with bounded derivative and
--   $$c_1e^{-|e|}\le q(e)\le c_2e^{-|e|}.$$
--
--   **Prior.** The prior $p$ is bounded and differentiable, and its score splits as $p'/p=s_1+s_2$, where:
--   1. $|s_1|\le S$ and $s_1$ is $L_2$-Lipschitz;
--   2. $\int|s_2|\le\Omega$.
--
--   **Gain.** Write $\Phi(c,y)$ for the expected gain from attacking at signal $y$ when all dissidents attack exactly below $y$ and the cost is $c$. This is `gain ς c (cutoff y) y`.
--
--   **Statement.** Suppose $S\varsigma\le\frac14$, and that $E_0\ge0$ satisfies
--   $$(c_2+\varsigma)\,c_2\,e^{\Omega+2E_0}\Big(15L_2\varsigma+\frac\Omega\varsigma\Big)<c_1.$$
--   Let $K_1=\frac23\big(\frac{c_2}{c_1}\big)^2e^{3\Omega+5/4}$. Then for every cost $c>0$ with
--   $$K_1e^{-3E_0/4}<\frac{c}{1+c}<1-K_1e^{-3E_0/4},$$
--   there is $x^*$ such that $\Phi(c,y)>0$ for all $y<x^*$ and $\Phi(c,y)<0$ for all $y>x^*$.
--
--   Proposition 5 asserts single crossing for all sufficiently small $\varsigma$ under regularity assumptions, without saying how small. This version makes the conditions explicit and applies simultaneously to a whole band of costs. The prior need not be regular at every scale; it suffices that its irregular part has total score mass small compared with $\varsigma$. This is what is needed to establish existence of the commitment action $c^*(\varsigma)$ via [Existence of $c^*(\varsigma)$ from single crossing on a band of costs](p2m:theorem/307d4bb9-3d87-5683-a3a5-853dc6576d0e) for priors that are irregular at other scales.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Proposition 5, p. 20 (unique cutoff equilibrium; global-games argument of Frankel, Morris and Pauzner 2003, cited p. 20)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Proposition 5, p. 20 (uniqueness part, quantitative): single crossing of the cutoff gain at a fixed noise level ς, with explicit conditions on ς, for noise comparable to e^{-|e|} and priors whose score is Lipschitz up to a part of small total mass. -/
theorem single_crossing_quantitative (G : RegimeGame) (p' s1 s2 q' : ℝ → ℝ) (Q' c1 c2 S P L2 Ω ς E0 c : ℝ)
    (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hpd : ∀ t, HasDerivAt G.p (p' t) t) (hpP : ∀ t, G.p t ≤ P)
    (hp' : ∀ t, p' t = G.p t * (s1 t + s2 t))
    (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
    (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
    (hqd : ∀ e, HasDerivAt G.q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q')
    (hc1 : 0 < c1) (hlo : ∀ e, c1 * Real.exp (-|e|) ≤ G.q e)
    (hhi : ∀ e, G.q e ≤ c2 * Real.exp (-|e|))
    (hSς : S * ς ≤ 1 / 4) (hE0 : 0 ≤ E0)
    (hcond : (c2 + ς) * c2 * Real.exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1)
    (hc : 0 < c)
    (hlev1 : 2 / 3 * (c2 / c1) ^ 2 * Real.exp (3 * Ω + 5 / 4) * Real.exp (-(3 / 4 * E0)) < c / (1 + c))
    (hlev2 : c / (1 + c) < 1 - 2 / 3 * (c2 / c1) ^ 2 * Real.exp (3 * Ω + 5 / 4) * Real.exp (-(3 / 4 * E0))) :
    ∃ xs : ℝ, (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by sorry

end ReputationExit
