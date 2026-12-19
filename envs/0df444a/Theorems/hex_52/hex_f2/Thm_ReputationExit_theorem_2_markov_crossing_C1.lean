-- Prove2me | Theorems.hex_52.hex_f2.Thm_ReputationExit_theorem_2_markov_crossing_C1
-- name    : ReputationExit.theorem_2_markov_crossing_C1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:50:25.855911+00:00
-- url     : https://prove2.me/theorems/52f2dbff-bcca-5f1f-98bb-e6ec43c6b1d1
-- title:
--   Theorem 2 single crossing for $C^1$ priors with bounded derivative
-- statement:
--   This is the single-crossing step of Theorem 2 for priors that are continuously differentiable with bounded derivative.
--
--   Let $\kappa$ satisfy the standing cost assumptions, $c^* \neq 0$, and let $(P_\tau)_{\tau>0}$ be prior densities such that, for every $\tau > 0$:
--
--   1. $P_\tau$ is continuously differentiable;
--   2. $P_\tau'$ is bounded;
--   3. $P_\tau\big(\tfrac{1}{1+c^*}\big) > 0$.
--
--   Then there are $\bar\tau > 0$ and $\bar\varsigma(\tau) > 0$ with $\bar\varsigma(\tau) \to 0$ as $\tau \to 0^+$ such that the following holds. Take any $\tau \in (0, \bar\tau)$ and any $\varsigma \in (0, \bar\varsigma(\tau))$, and let $G$ be the regime game with prior $P_\tau$. Suppose Assumption 3 holds at $\varsigma$, $\operatorname{var}(\theta) = \tau$, $c^* \in c^*(0)$ and $\tfrac{1}{1+c^*} < \mu$. Then the cutoff gain $\Phi(y) = U(c^*, y, y)$ changes sign exactly once:
--   $$\Phi(y) > 0 \text{ for } y < x^*, \qquad \Phi(y) < 0 \text{ for } y > x^* .$$
--
--   This is the open target `theorem_2_markov_crossing` for smooth priors with bounded derivative. It covers the normal-normal structures of footnote 21 and most priors used in applications.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Theorem 2 (p. 22) and its proof (p. 36); single-crossing step under smooth priors

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_markov_crossing_C1 (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ContDiff ℝ 1 (P τ) ∧ (∃ M : ℝ, ∀ x, |deriv (P τ) x| ≤ M) ∧
      0 < P τ (1 / (1 + cstar))) :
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
