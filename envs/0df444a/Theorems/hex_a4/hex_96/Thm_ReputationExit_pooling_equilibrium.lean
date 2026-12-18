-- Prove2me | Theorems.hex_a4.hex_96.Thm_ReputationExit_pooling_equilibrium
-- name    : ReputationExit.pooling_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:29.415104+00:00
-- url     : https://prove2.me/theorems/a4966e9c-2543-5495-811e-5949d110d4bb
-- title:
--   High-payoff pooling equilibrium: $\bar U\ge V_*$
-- statement:
--   Consider a stage game satisfying the standing assumptions and Assumption 1, with nonempty short-run action spaces, and let $c^*$ be a lower Stackelberg action that is strictly $c^*$-incentive compatible (with $\delta=1$). Then for every prior $p=\mu_0(\omega_R)\in(0,1)$ the reputation game has a sequential equilibrium, and
--
--   $$
--   \bar U\;=\;\sup\{\text{rational-type payoffs of sequential equilibria}\}\ \ge\ V_* .
--   $$
--
--   The equilibrium is the pooling profile from the proof of Proposition 3: both types play $c^*$, and the short-run players play some $\alpha^*\in N(c^*)$, as long as only $c^*$ has been observed. After any other action the rational type is revealed, plays $0$ forever, and the short-run players play some $\alpha_0\in N(0)$. Strict $c^*$-incentive compatibility makes the deviation unprofitable.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 3, Appendix pp. 28-29 ("This gives the existence of a high-payoff equilibrium in which all long-run player types pool on c*, guaranteeing Ubar >= V_* >= M")

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

namespace ReputationExit

open Filter Set Topology

theorem pooling_equilibrium {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)] (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar)
    (hIC : G.toEnv.StrictIC 1 cstar) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (G.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
      G.toEnv.lowerStackelberg 1 ≤ G.toEnv.upperSeq cstar 1 p := by sorry

end ReputationExit
