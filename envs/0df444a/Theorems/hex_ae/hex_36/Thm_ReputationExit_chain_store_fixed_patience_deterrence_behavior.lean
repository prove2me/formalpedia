-- Prove2me | Theorems.hex_ae.hex_36.Thm_ReputationExit_chain_store_fixed_patience_deterrence_behavior
-- name    : ReputationExit.chain_store_fixed_patience_deterrence_behavior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:19:54.773432+00:00
-- url     : https://prove2.me/theorems/ae367fa9-c4e0-58a9-9387-c3edfa395dcd
-- title:
--   Chain store at a fixed discount factor, Fight incentive compatible: always fight, never enter, payoff $PF(d)$
-- statement:
--   At any fixed discount factor at which Fight is strictly incentive compatible, Markov equilibria of the chain store are pure deterrence on the path of play. The incumbent always fights and no entrant ever enters (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 19, third observation, with Theorem 1 at a fixed discount factor as in Appendix B.3, p. 42, in the chain-store game of Tables 1–2, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)} .
--   $$
--
--   **Statement.** Suppose
--   $$
--   V_0(d)<d\varepsilon\,PF(d)\qquad\text{and}\qquad (2-\eta)+d\Big(1-\frac\eta2\Big)V_0(d)<PF(d),
--   $$
--   which is strict incentive compatibility of Fight at $d$. Then for every prior $p\in(0,1)$ on the rational type:
--
--   1. Markov perfect equilibria exist;
--   2. in every Markov perfect equilibrium $(\sigma,\mu)$, at every history $h$ reached with positive probability, the rational incumbent plays Fight for sure and the entrant enters with probability $0$;
--   3. the lowest Markov equilibrium payoff equals $PF(d)$.
--
--   On the equilibrium path, then, entry is deterred forever and the market survives each period with probability $1-\eta$. The incumbent collects $(1-\eta)(2-\delta)$ in every period it survives, which sums to $PF(d)$.
--
--   **Formalization Note.** `histProb σ.long σ.short h` is the probability of reaching $h$. The entrant's mixed action at $h$ is `σ.short h 0`, and its mass on `in_` is the entry probability.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 19 (third observation); Theorem 1, pp. 14-17; Appendix B.3, p. 42; chain-store game, Tables 1-2, p. 18

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore MeasureTheory

/-- Luo, arXiv:2404.18884v8, Section 4, p. 19 (third observation: the rational incumbent always fights and entrants never enter), with Theorem 1 at a fixed discount factor (Appendix B.3, p. 42), in the chain-store game (Tables 1-2, p. 18): at d ∈ (0,1] where Fight is strictly incentive compatible, at every prior p ∈ (0,1) Markov equilibria exist, in every Markov equilibrium the incumbent fights and the entrant stays out with probability one on every positive-probability history, and the lowest Markov payoff is PF(d). -/
theorem chain_store_fixed_patience_deterrence_behavior (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hin : 2 * ε / (1 - d * ε) < d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))
    (hout : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) <
      (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
      (∀ σ μ, (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ →
        ∀ h, 0 < (game δ ε η).toEnv.histProb σ.long σ.short h →
          σ.long h = PMF.pure (fight δ ε η) ∧
          ((σ.short h 0 : ProbabilityMeasure EntrantAction) : Measure EntrantAction)
            {EntrantAction.in_} = 0) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by sorry

end ReputationExit
