-- Prove2me | Theorems.hex_bb.hex_be.Thm_ReputationExit_theorem_1_forward
-- name    : ReputationExit.theorem_1_forward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:20:36.400379+00:00
-- url     : https://prove2.me/theorems/bbbefa0c-9b8f-5522-9c67-15d3ab51d4c6
-- title:
--   Theorem 1 (Markov commitment), sufficiency: StrictIC $\Rightarrow$ $\underline V_{\mathcal M}(p)=\underline V^*$
-- statement:
--   This is the first (sufficiency) clause of **Theorem 1 (Markov commitment)** of Luo, *Reputation in the Shadow of Exit*.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1, with discount factor $\delta = 1$ in the normalisation used by the model, a lower Stackelberg action $c^*$ of the long-run player, and a prior probability $p\in(0,1)$ that the long-run player is the commitment type who always plays $c^*$. Suppose $c^*$ satisfies the **strict incentive-compatibility condition** (StrictIC). Then:
--
--   1. a Markov perfect equilibrium exists, i.e. the set of Markov equilibrium payoffs $\mathcal M(p)$ is non-empty;
--   2. in every Markov perfect equilibrium $(\sigma,\mu)$, the rational long-run player plays the pure action $c^*$ at every history $h$ reached with positive probability;
--   3. the lowest Markov equilibrium payoff equals the lower Stackelberg payoff:
--   $$\underline V_{\mathcal M}(p) = \underline V^*.$$
--
--   Thus, under strict incentive compatibility, Markov reputation dynamics deliver exactly commitment to $c^*$ and the Stackelberg payoff for every prior, not only in the patient limit.
--
--   **Formalization Note** This is clause 1 of `ReputationExit.theorem_1_v2`, stated separately and without the connectedness hypothesis `G.ConnectedNash cstar`, which this direction does not need. The full `theorem_1_v2` was disproved through its second (necessity) clause.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (Markov Commitment), first clause, pp. 14-17 (proof in Section 4 / Appendix)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false
open Filter Set Topology

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Theorem 1 (Markov Commitment), first clause, pp. 14--17. -/
theorem theorem_1_forward {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hIC : G.toEnv.StrictIC 1 cstar)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (G.toEnv.markovPayoffs cstar 1 p).Nonempty ∧
      (∀ σ μ, G.toEnv.IsMarkovPerfect cstar 1 p σ μ →
        ∀ h, 0 < G.toEnv.histProb σ.long σ.short h → σ.long h = PMF.pure cstar) ∧
      G.toEnv.lowerMarkov cstar 1 p = G.toEnv.lowerStackelberg 1 := by sorry

end ReputationExit
