-- Prove2me | Theorems.hex_7a.hex_c3.Thm_ReputationExit_theorem_3_converse_fail_one
-- name    : ReputationExit.theorem_3_converse_fail_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:35:33.813696+00:00
-- url     : https://prove2.me/theorems/7ac37151-e5c4-510f-8aee-7fe0e9eff0da
-- title:
--   Theorem 3 converse, IC failing at β = 1 near δ = 1: Markov equilibria separate at the start
-- statement:
--   This is the **third case of the converse of Theorem 3** (asymptotic Markov commitment) of Luo, *Reputation in the Shadow of Exit*: incentive compatibility fails at $\beta=1$ for discount factors arbitrarily close to one. It applies the third case of the proof of the Theorem 1 converse (pp. 33–34) along such discount factors.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1, with a commitment action $c^*(\delta)$ for each $\delta$. Write $\mathrm{rv}_\delta(\alpha,c)=\mathrm{pay}(\alpha,c)/(1-\delta\,\mathrm{surv}(\alpha,c))$. Suppose that for $\delta$ arbitrarily close to $1$, for every $a\in N(c^*(\delta))$,
--   $$\mathrm{rv}_\delta(a,c^*(\delta))<f(a,0)\big[v(a,0)+\delta\,\underline V_0(\delta)\big].$$
--   Then for $\delta$ arbitrarily close to $1$, for every prior $p=\mu_0(\omega_R)\in(0,1)$ and every Markov perfect equilibrium $(\sigma,\mu)$:
--
--   1. the rational type plays $0$ with positive probability at the initial history;
--   2. the payoff has the form $f(a,0)[v(a,0)+\delta w]$, with $a\in N(\beta c^*(\delta))$ for some $\beta\in[1-p,1)$ and $w\in[\underline V_0(\delta),\bar V_0(\delta)]$.
--
--   The fixed-$\delta$ statements are [no pooling](p2m:theorem/74dec1aa-32e9-5761-8998-21fc5eaa8def) and [the payoff form](p2m:theorem/36b3ffa5-a5a8-5451-be33-e20ff01c4c00).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 3 (converse) and Definition B.1, p. 42; Proof of Theorem 1 (Converse), third case, pp. 33-34

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3 (converse), p. 42, third case of the proof of Theorem 1 (converse), pp. 33-34, applied at discount factors close to one. -/
theorem theorem_3_converse_fail_one {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing)
    (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hfreq : ∃ᶠ δ in 𝓝[<] (1 : ℝ), ∀ a ∈ G.toEnv.resp (PMF.pure (cs δ)),
      G.toEnv.repeatedValue δ a (cs δ) <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ)) :
    ∃ᶠ δ in 𝓝[<] (1 : ℝ), ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ (σ : G.toEnv.Strategy)
      (μ : G.toEnv.History → ℝ), G.toEnv.IsMarkovPerfect (cs δ) δ p σ μ →
        σ.long [] G.toEnv.zero ≠ 0 ∧
        ∃ β ∈ Set.Ico (1 - p) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary β (cs δ)),
          ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
            G.toEnv.eqPayoff δ σ =
              G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) := by sorry

end ReputationExit
