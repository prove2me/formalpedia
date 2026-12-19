-- Prove2me | Theorems.hex_74.hex_de.Thm_ReputationExit_theorem_1_converse_no_pooling
-- name    : ReputationExit.theorem_1_converse_no_pooling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:24:01.955597+00:00
-- url     : https://prove2.me/theorems/74dec1aa-32e9-5761-8998-21fc5eaa8def
-- title:
--   Theorem 1 converse, IC failing at β = 1: no Markov equilibrium pools on c* at the start
-- statement:
--   This is the first step of the **third case of the converse of Theorem 1** of Luo, *Reputation in the Shadow of Exit*, in which incentive compatibility fails at $\beta=1$. The source says: "Then there cannot be an equilibrium where the long-run player imitates $c^*$ for sure." The statement is proved at an arbitrary fixed discount factor $\delta\in(0,1]$; $\delta=1$ is the undiscounted game.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1, with commitment action $c^*$. Write $\mathrm{pay}(\alpha,c)=\mathbb E_\alpha[f(a,c)v(a,c)]$ and $\mathrm{surv}(\alpha,c)=\mathbb E_\alpha[f(a,c)]$. Let
--   $$\mathrm{rv}_\delta(\alpha,c)=\frac{\mathrm{pay}(\alpha,c)}{1-\delta\,\mathrm{surv}(\alpha,c)}$$
--   be the value of repeating $(\alpha,c)$ forever, and let $\underline V_0(\delta)$ be the lowest static Nash payoff at $0$.
--
--   Assume IC fails at $\beta=1$ in the following form: for every $a\in N(c^*)$,
--   $$\mathrm{rv}_\delta(a,c^*)<f(a,0)\big[v(a,0)+\delta\,\underline V_0(\delta)\big].$$
--   Then for every prior $\mu_0(\omega_R)\in(0,1)$ and every Markov perfect equilibrium $(\sigma,\mu)$, the rational type plays $0$ with positive probability at the initial history:
--   $$\sigma_L(\emptyset)(0)>0 .$$
--   In particular, no Markov perfect equilibrium has the rational type imitate $c^*$ for sure.
--
--   The hypothesis is the paper's failure of IC at $\beta=1$, $f(a,0)[v(a,0)+\bar V_0]>f(a,c^*)[v(a,c^*)+V_*]$, specialised to the case the paper's converse assumes:
--
--   - $N(0)$ is single-valued, so $\underline V_0=\bar V_0$;
--   - $N(c^*)$ is single-valued, so $\mathrm{rv}_\delta(a,c^*)=V_*$ for its unique element $a$, and the right side of the paper's inequality equals $V_*$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 1 (Converse), third case, pp. 33-34; Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), third case, pp. 33-34 ("there cannot be an equilibrium where the long-run player imitates c* for sure"), at a fixed discount factor `δ ∈ (0,1]` (Appendix B.3). -/
theorem theorem_1_converse_no_pooling {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hfail : ∀ a ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ a cstar <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) :
    σ.long [] G.toEnv.zero ≠ 0 := by sorry

end ReputationExit
