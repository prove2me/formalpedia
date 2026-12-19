-- Prove2me | Theorems.hex_8c.hex_db.Thm_ReputationExit_theorem_2_markov_crossing_smooth_noise
-- name    : ReputationExit.theorem_2_markov_crossing_smooth_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:31:50.305228+00:00
-- url     : https://prove2.me/theorems/8cdbeff8-378b-5c74-a6ff-840422471d4b
-- title:
--   Theorem 2, Markov crossing step: single crossing for regular noise and arbitrary priors
-- statement:
--   The crossing step in the proof of Theorem 2 of Luo, *Reputation in the Shadow of Exit* (Appendix, pp. 36–37, via Proposition 5, pp. 20–21), for every family of priors, when the noise is regular.
--
--   **Setting.** This is the regime-change game of Section 5, with punishment levels $[0,\bar c]$ and cost $\kappa$ as in Theorem 2, a commitment action $c^*\ne0$, and priors $P_\tau$ with mean $\mu$ and variance $\tau$. Signals are $x=\theta+\varsigma e$ with noise density $q$.
--
--   **Hypothesis on the noise.** $q$ is differentiable, and for some constant $A$,
--   $$q(w)(1+w^2)^2\le A,\qquad |q'(w)|(1+w^2)^2\le A\qquad\text{for all } w .$$
--   Normal and logistic noise qualify. Nothing is assumed about the priors $P_\tau$ beyond what the statement itself requires.
--
--   **Statement.** There are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$, with $\bar\varsigma(\tau)\to0$ as $\tau\downarrow0$, such that the following holds for every $\tau<\bar\tau$ and $0<\varsigma<\bar\varsigma(\tau)$. Suppose Assumption 3 holds at $\varsigma$, the prior has variance $\tau$, $c^*\in c^*(0)$ and $\frac1{1+c^*}<\mu$. Then the gain $\Phi(y)$ from attacking at one's own cutoff $y$, against cost $c^*$, crosses zero exactly once:
--   $$\Phi(y)>0\ \text{ for } y<x^*,\qquad \Phi(y)<0\ \text{ for } y>x^* .$$
--
--   This is the open platform leaf `theorem_2_markov_crossing` with the noise hypothesis added and **no** hypothesis on the priors. Earlier variants needed Lipschitz, $C^1$ or Gaussian priors. The only remaining gap to the leaf itself is the regularity of the noise.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix proof of Theorem 2 (pp. 36-37) using Proposition 5 (pp. 20-21) and its proof (pp. 35-36)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, proof of Theorem 2 (Appendix, pp. 36-37) via Proposition 5 (pp. 20-21): the Markov-uniqueness crossing step of Theorem 2 (the open platform leaf theorem_2_markov_crossing) holds for every family of priors when the noise density q and its derivative decay like |w|^(-4). -/
theorem theorem_2_markov_crossing_smooth_noise (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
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

end ReputationExit
