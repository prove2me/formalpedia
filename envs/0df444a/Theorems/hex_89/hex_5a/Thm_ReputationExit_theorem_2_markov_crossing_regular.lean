-- Prove2me | Theorems.hex_89.hex_5a.Thm_ReputationExit_theorem_2_markov_crossing_regular
-- name    : ReputationExit.theorem_2_markov_crossing_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:07:37.723333+00:00
-- url     : https://prove2.me/theorems/895ab754-025d-55de-a87f-11009e4ea54c
-- title:
--   Single crossing at $c^*$ for regular priors (Theorem 2, repaired)
-- statement:
--   This is a repaired version of the open leaf [single crossing at $c^*$](p2m:theorem/bd810800-c118-5b95-838f-914800bb9d85) of Theorem 2 (Section 5.2, p. 22; Appendix, p. 36). It has the same conclusion as that leaf, plus an explicit regularity hypothesis on the priors.
--
--   Fix the regime game data:
--
--   1. the punishment bound $\bar c > 0$ and the cost function $\kappa$;
--   2. the noise density $q$ and the prior mean $\mu$;
--   3. a commitment posture $c^* \ne 0$;
--   4. a family of prior densities $P_\tau$ indexed by the variance $\tau$.
--
--   Assume in addition that for every $\tau > 0$ the log-prior $\log P_\tau$ is globally Lipschitz and strictly differentiable at the risk-dominant threshold $\theta_{c^*} = \frac{1}{1+c^*}$. Then there are $\bar\tau > 0$ and noise bounds $\bar\varsigma(\tau) > 0$, with $\bar\varsigma(\tau) \to 0$ as $\tau \to 0$, such that the following holds for every $\tau \in (0,\bar\tau)$ and $\varsigma \in (0,\bar\varsigma(\tau))$. Suppose Assumption 3 holds at $\varsigma$, the prior has variance $\tau$, $c^* \in c^*(0)$, and $\frac{1}{1+c^*} < \mu$. Then the cutoff gain $\Phi_\varsigma(c^*,\cdot)$ crosses zero exactly once:
--   $$\exists x^*:\quad \Phi_\varsigma(c^*,y) > 0 \ (y < x^*),\qquad \Phi_\varsigma(c^*,y) < 0 \ (y > x^*).$$
--
--   With this hypothesis, the equilibrium of the dissidents at the commitment posture is unique for small noise. This is the step of Theorem 2 that Assumption 3 alone does not seem to deliver.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Section 5.2, Theorem 2 (p. 22) and Appendix, proofs of Proposition 5 and Theorem 2 (pp. 35-36); repaired version of the leaf theorem_2_markov_crossing with an explicit regularity hypothesis on log P_tau

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_markov_crossing_regular (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ∃ L b : ℝ,
      (∀ s t, |Real.log (P τ s) - Real.log (P τ t)| ≤ L * |s - t|) ∧
      HasStrictDerivAt (fun θ => Real.log (P τ θ)) b (1 / (1 + cstar))) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) := by sorry
