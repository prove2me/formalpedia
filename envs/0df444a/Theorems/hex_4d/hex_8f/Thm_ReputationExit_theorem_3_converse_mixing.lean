-- Prove2me | Theorems.hex_4d.hex_8f.Thm_ReputationExit_theorem_3_converse_mixing
-- name    : ReputationExit.theorem_3_converse_mixing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:15:44.35663+00:00
-- url     : https://prove2.me/theorems/4d8f06e2-b86b-5f7f-a8f4-b0a12c105de8
-- title:
--   Theorem 3 converse, mixing case: binding beliefs and mixing Markov equilibria near δ = 1
-- statement:
--   This is the **mixing case of the converse of Theorem 3** (asymptotic Markov commitment) of Luo, *Reputation in the Shadow of Exit*. It applies the second case of the proof of the Theorem 1 converse (pp. 32–33) at discount factors close to one.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. For each $\delta\in(0,1)$ let $c^*(\delta)$ be a lower Stackelberg action, with lower Stackelberg payoff $V_*(\delta)$ and best static Nash payoff $\bar V_0(\delta)$ at $0$. Write
--   $$g_\delta(\alpha)=\mathrm{pay}(\alpha,c^*(\delta))+\delta\,\mathrm{surv}(\alpha,c^*(\delta))\,V_*(\delta)-\mathrm{pay}(\alpha,0)-\delta\,\mathrm{surv}(\alpha,0)\,\bar V_0(\delta).$$
--
--   Suppose that for discount factors $\delta$ arbitrarily close to $1$:
--
--   1. $N(\beta c^*(\delta))$ is connected for every $\beta\in[0,1]$;
--   2. IC holds strictly at $\beta=1$: $g_\delta>0$ on $N(c^*(\delta))$;
--   3. weak IC fails at an interior belief: $g_\delta(\alpha)\le0$ for some $\beta\in(0,1)$ and some $\alpha\in N(\beta c^*(\delta))$.
--
--   Then, for discount factors arbitrarily close to $1$, there are $\hat\beta(\delta)\in(0,1)$ and $a(\delta)\in N(\hat\beta(\delta)c^*(\delta))$ with $g_\delta(a(\delta))=0$. Moreover, for every prior $\mu_0(\omega_R)\in(1-\hat\beta(\delta),1)$, the value
--   $$\mathrm{pay}(a,0)+\delta\,\mathrm{surv}(a,0)\,\bar V_0(\delta)$$
--   is a Markov equilibrium payoff of the rational type. In this equilibrium the rational type mixes between $c^*(\delta)$ and $0$ in the first period.
--
--   Hypothesis 3 is the interior form of the failure of asymptotic weak $c^*$-incentive compatibility (Definition B.1). The separating case is [theorem_3_converse_separating](p2m:theorem/df12ed67-e0a4-5a53-bc35-24e459750608).
--
--   **Formalization Note** As in [the fixed-$\delta$ statement](p2m:theorem/19e102f8-5a36-5aa4-92c1-bee52786687d), the paper's final monotonicity comparison with $V_*(\delta)$ is not part of the statement.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 3 (converse) and Definition B.1, p. 42; Proof of Theorem 1 (Converse), second case, pp. 32-33

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3 (converse), p. 42, second case of the proof of Theorem 1 (converse), pp. 32-33, applied at discount factors close to one. -/
theorem theorem_3_converse_mixing {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)] (G : StageGame n A Y)
    (hG : G.Standing) (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ))
    (hfreq : ∃ᶠ δ in 𝓝[<] (1 : ℝ), G.ConnectedNash (cs δ) ∧
      (∀ r ∈ G.toEnv.resp (PMF.pure (cs δ)),
        G.toEnv.pay r G.toEnv.zero +
            δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) <
          G.toEnv.pay r (cs δ) + δ * (G.toEnv.surv r (cs δ) * G.toEnv.lowerStackelberg δ)) ∧
      (∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ G.toEnv.resp (G.toEnv.binary β (cs δ)),
        G.toEnv.pay r (cs δ) + δ * (G.toEnv.surv r (cs δ) * G.toEnv.lowerStackelberg δ) ≤
          G.toEnv.pay r G.toEnv.zero +
            δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ))) :
    ∃ᶠ δ in 𝓝[<] (1 : ℝ), ∃ βh ∈ Set.Ioo (0 : ℝ) 1,
      ∃ a ∈ G.toEnv.resp (G.toEnv.binary βh (cs δ)),
        G.toEnv.pay a (cs δ) + δ * (G.toEnv.surv a (cs δ) * G.toEnv.lowerStackelberg δ) =
          G.toEnv.pay a G.toEnv.zero +
            δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic δ) ∧
        ∀ p ∈ Set.Ioo (1 - βh) 1,
          G.toEnv.pay a G.toEnv.zero +
              δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic δ) ∈
            G.toEnv.markovPayoffs (cs δ) δ p := by sorry

end ReputationExit
