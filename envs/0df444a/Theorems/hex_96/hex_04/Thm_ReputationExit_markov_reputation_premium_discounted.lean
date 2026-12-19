-- Prove2me | Theorems.hex_96.hex_04.Thm_ReputationExit_markov_reputation_premium_discounted
-- name    : ReputationExit.markov_reputation_premium_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:43:08.592043+00:00
-- url     : https://prove2.me/theorems/96047e08-8866-573e-8e79-73eb4c02bebf
-- title:
--   Reputation premium at a fixed discount factor: $\bar U^M_\delta(1)<\underline U^M_\delta(p)$
-- statement:
--   This is the discounted version, at a fixed discount factor $\delta\in(0,1]$ as in Appendix B.3, of the second takeaway of Theorem 1 in Luo, *Reputation in the Shadow of Exit* (p. 15): "it shows (relative to Proposition 2) the long-run player attains a strictly higher payoff when they have incentives for reputation formation than their best Markov payoff in the game without reputation." Appendix B.3 (p. 41) notes that the results of the main text carry over to the discounted game "by continuity of the payoff parameters in the discount rate".
--
--   Let $G$ be a stage game satisfying the standing assumptions, with nonempty action sets, and satisfying Assumption 1. Fix a discount factor $\delta\in(0,1]$. Let $c^*$ be a lower Stackelberg action at $\delta$, and assume strict $c^*$ incentive compatibility at $\delta$:
--   $$f(\alpha,0)\big[v(\alpha,0)+\delta\bar V_0(\delta)\big]<f(\alpha,c^*)\big[v(\alpha,c^*)+\delta V_*(\delta)\big]\quad\text{for all }\beta\in[0,1],\ \alpha\in N(\beta c^*).$$
--   Write $\underline U^M_\delta(\mu_0)$ and $\bar U^M_\delta(\mu_0)$ for the lowest and highest Markov perfect equilibrium payoffs of the rational type at discount factor $\delta$ and prior $\mu_0(\omega_R)$. Then for every $p\in(0,1)$:
--
--   1. $\bar U^M_\delta(1)=\bar V_0(\delta)$;
--   2. $\underline U^M_\delta(p)=V_*(\delta)$;
--   3. $\bar U^M_\delta(1)<\underline U^M_\delta(p)$.
--
--   So at every fixed level of patience, reputational incentives strictly raise the long-run player's Markov payoff above the complete-information Markov payoffs.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 3.3, discussion after Theorem 1, p. 15; Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, discussion of Theorem 1, p. 15 (reputation strictly raises the Markov payoff relative to Proposition 2), at a fixed discount factor as in Appendix B.3. -/
theorem markov_reputation_premium_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar) (hIC : G.toEnv.StrictIC δ cstar)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    G.toEnv.upperMarkov cstar δ 1 = G.toEnv.upperStatic δ ∧
    G.toEnv.lowerMarkov cstar δ p = G.toEnv.lowerStackelberg δ ∧
    G.toEnv.upperMarkov cstar δ 1 < G.toEnv.lowerMarkov cstar δ p := by sorry

end ReputationExit
