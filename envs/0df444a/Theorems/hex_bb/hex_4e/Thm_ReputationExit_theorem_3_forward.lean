-- Prove2me | Theorems.hex_bb.hex_4e.Thm_ReputationExit_theorem_3_forward
-- name    : ReputationExit.theorem_3_forward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:33:48.849467+00:00
-- url     : https://prove2.me/theorems/bb4ed0d0-e82d-55fb-a4ac-4ab918eb9fc5
-- title:
--   Theorem 3 (discounted Markov commitment), sufficiency: asymptotic IC $\Rightarrow$ $\underline U^M(\delta)\to V_*(\delta)$
-- statement:
--   This is the first (sufficiency) clause of **Theorem 3** (Appendix B.3) of Luo, *Reputation in the Shadow of Exit*: the discounted version of the Markov commitment theorem.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. For each discount factor $\delta\in(0,1)$ let $c^*(\delta)$ be a selected lower Stackelberg action at $\delta$, and let the set of types be $\Omega(\delta)=\{\omega_R,\omega_{c^*(\delta)}\}$, with prior probability $p\in(0,1)$ on the rational type $\omega_R$. Suppose the long-run player **asymptotically satisfies strict $c^*$ incentive compatibility** (Definition B.1): there is $\underline\delta<1$ such that for every $\delta\in(\underline\delta,1)$, every $\beta\in[0,1]$ and every $\alpha\in N(\beta c^*(\delta))$,
--   $$f(\alpha,c^*(\delta))\big[v(\alpha,c^*(\delta))+\delta V_*(\delta)\big] > f(\alpha,0)\big[v(\alpha,0)+\delta \bar V_0(\delta)\big].$$
--   Then:
--
--   1. for all $\delta$ close enough to $1$, Markov perfect equilibria of the $\delta$-discounted game exist;
--   2. the lowest Markov equilibrium payoff approaches the lower Stackelberg payoff:
--   $$\lim_{\delta\uparrow1}\big|\underline U^M(\delta)-V_*(\delta)\big|=0.$$
--
--   Thus a patient long-run player who is incentive compatible at the Stackelberg action secures almost the Stackelberg payoff in every Markov equilibrium, even though the Stackelberg action itself may depend on $\delta$.
--
--   **Formalization Note** This is clause 1 of `ReputationExit.theorem_3_v2`, stated separately and without the connectedness hypothesis on $N(c^*(\delta))$, which this direction does not use. The full `theorem_3_v2` was disproved through its second (converse) clause.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix B.3, Definition B.1 and Theorem 3 (first clause), pp. 41-42

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

namespace ReputationExit

open Filter Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3 (discounted Markov commitment), first clause, p. 42. -/
theorem theorem_3_forward {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ))
    (hIC : G.toEnv.AsymptoticStrictIC cs) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ᶠ δ in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs (cs δ) δ p).Nonempty) ∧
      Tendsto (fun δ => |G.toEnv.lowerMarkov (cs δ) δ p - G.toEnv.lowerStackelberg δ|)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by sorry

end ReputationExit
