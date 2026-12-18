-- Prove2me | Theorems.hex_c2.hex_97.Thm_ReputationExit_reveal_equilibrium
-- name    : ReputationExit.reveal_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:29.579247+00:00
-- url     : https://prove2.me/theorems/c2971804-b948-5b10-a2b6-7016d6d8000c
-- title:
--   Low-payoff equilibrium: reveal in the first period, then $V_*$
-- statement:
--   Consider a stage game satisfying the standing assumptions and Assumption 1, with nonempty short-run action spaces, and let $c^*$ be a lower Stackelberg action that is strictly $c^*$-incentive compatible (with $\delta=1$). Let $p=\mu_0(\omega_R)\in(0,1)$ and let $\alpha\in N\big((1-p)c^*\big)$ be any short-run best reply to the first-period unconditional action $p\,\delta_0+(1-p)\,\delta_{c^*}$. Then a sequential equilibrium exists, and
--
--   $$
--   \underline U\ \le\ f(\alpha,0)\,v(\alpha,0)+f(\alpha,0)\,V_* ,
--   $$
--
--   where $\underline U$ is the infimum of the rational type's sequential-equilibrium payoffs.
--
--   The equilibrium is the low-payoff profile from the proof of Proposition 3. In the first period the rational type plays $0$ and the short-run players play $\alpha$. From the second period on, play continues with value $V_*$ regardless of the first-period action: the long-run player plays $c^*$ and the short-run players play a minimizer $\alpha^*\in N(c^*)$ of the repeated value, and any later deviation from $c^*$ is punished by $0$ and $N(0)$ forever. Because the continuation does not depend on the first action, Assumption 1 makes $0$ optimal in the first period.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 3, Appendix pp. 28-29 (the strategy profile (1)-(2) and the payoff bound sup_{alpha in N(beta c*)} F(alpha)(vbar + V_*))

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

namespace ReputationExit

open Filter Set Topology

theorem reveal_equilibrium {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)] (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar)
    (hIC : G.toEnv.StrictIC 1 cstar) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (α : MixedProfile A) (hα : α ∈ G.toEnv.resp (G.toEnv.binary (1 - p) cstar)) :
    (G.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
      G.toEnv.lowerSeq cstar 1 p ≤
        G.toEnv.pay α G.toEnv.zero + G.toEnv.surv α G.toEnv.zero * G.toEnv.lowerStackelberg 1 := by sorry

end ReputationExit
