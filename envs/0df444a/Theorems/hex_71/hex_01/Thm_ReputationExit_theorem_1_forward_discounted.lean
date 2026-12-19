-- Prove2me | Theorems.hex_71.hex_01.Thm_ReputationExit_theorem_1_forward_discounted
-- name    : ReputationExit.theorem_1_forward_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:35:41.060574+00:00
-- url     : https://prove2.me/theorems/710183de-050c-5cc9-840b-14b64e96a6f2
-- title:
--   Markov commitment at fixed $\delta$: StrictIC$_\delta$ $\Rightarrow$ $\underline U^M(\delta)=V_*(\delta)$
-- statement:
--   This is the Markov commitment theorem (first clause of **Theorem 1**) of Luo, *Reputation in the Shadow of Exit*, at an arbitrary **fixed** discount factor $\delta\in(0,1]$. Appendix B.3 applies this fixed-$\delta$ statement at each $\delta$ to obtain Theorem 3.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. Fix $\delta\in(0,1]$, a lower Stackelberg action $c^*$ for discount factor $\delta$, and a prior probability $p\in(0,1)$ of the rational type. Suppose $c^*$ satisfies **strict incentive compatibility at $\delta$**: for every $\beta\in[0,1]$ and every $\alpha\in N(\beta c^*)$,
--   $$f(\alpha,0)\big[v(\alpha,0)+\delta\,\bar V_0(\delta)\big] < f(\alpha,c^*)\big[v(\alpha,c^*)+\delta\,V_*(\delta)\big].$$
--   Then:
--
--   1. Markov perfect equilibria of the $\delta$-discounted game exist;
--   2. in every Markov perfect equilibrium, the rational long-run player plays $c^*$ at every history reached with positive probability;
--   3. the lowest Markov equilibrium payoff equals the lower Stackelberg payoff, exactly:
--   $$\underline U^M(\delta)=V_*(\delta).$$
--
--   For $\delta=1$ this is `ReputationExit.theorem_1_forward`. It also implies `ReputationExit.theorem_3_forward`, where the gap $|\underline U^M(\delta)-V_*(\delta)|$ is in fact eventually $0$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (first clause, pp. 14-17) and its use in Appendix B.3 (Definition B.1, Theorem 3, pp. 41-42)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Theorem 1 (pp. 14--17) at a fixed discount factor; the fixed-`δ` step of Theorem 3 (p. 42). -/
theorem theorem_1_forward_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar) (hIC : G.toEnv.StrictIC δ cstar)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (G.toEnv.markovPayoffs cstar δ p).Nonempty ∧
      (∀ σ μ, G.toEnv.IsMarkovPerfect cstar δ p σ μ →
        ∀ h, 0 < G.toEnv.histProb σ.long σ.short h → σ.long h = PMF.pure cstar) ∧
      G.toEnv.lowerMarkov cstar δ p = G.toEnv.lowerStackelberg δ := by sorry

end ReputationExit
