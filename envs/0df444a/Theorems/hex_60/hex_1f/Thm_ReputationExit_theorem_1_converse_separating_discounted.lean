-- Prove2me | Theorems.hex_60.hex_1f.Thm_ReputationExit_theorem_1_converse_separating_discounted
-- name    : ReputationExit.theorem_1_converse_separating_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:46:50.281467+00:00
-- url     : https://prove2.me/theorems/601fc4a7-9d61-5cec-8f75-06ccdc00f4df
-- title:
--   Converse (IC fails at $\beta=0$) at fixed $\delta$: separating MPE keeps $\underline U^M(\delta)$ below $V_*(\delta)$
-- statement:
--   This is the first case of the **converse of the Markov commitment theorem** of Luo, *Reputation in the Shadow of Exit* (proof of Theorem 1, p. 32), at an arbitrary **fixed** discount factor $\delta\in(0,1]$, with the gap assumption $\bar V_0(\delta)<V_*(\delta)$. Appendix B.3 transfers the undiscounted arguments to the discounted game in this way for Theorem 3.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. Let $c^*$ be a lower Stackelberg action at $\delta$, $V_*(\delta)$ the lower Stackelberg payoff and $\bar V_0(\delta)$ the best static Nash payoff at $0$. Write $\mathrm{pay}(\alpha,c)=\mathbb E_\alpha[f(a,c)v(a,c)]$ and $\mathrm{surv}(\alpha,c)=\mathbb E_\alpha[f(a,c)]$. Assume:
--
--   1. **IC fails strictly at $\beta=0$:** for all $\alpha\in N(0)$,
--   $$\mathrm{pay}(\alpha,c^*)+\delta\,\mathrm{surv}(\alpha,c^*)\,V_*(\delta) < \mathrm{pay}(\alpha,0)+\delta\,\mathrm{surv}(\alpha,0)\,\bar V_0(\delta);$$
--   2. **IC holds at $\beta=1$:** for all $\alpha\in N(c^*)$,
--   $$\mathrm{pay}(\alpha,0)+\delta\,\mathrm{surv}(\alpha,0)\,\bar V_0(\delta) \le \mathrm{pay}(\alpha,c^*)+\delta\,\mathrm{surv}(\alpha,c^*)\,V_*(\delta);$$
--   3. **gap:** $\bar V_0(\delta)<V_*(\delta)$.
--
--   Then there is $\varepsilon>0$ such that for every prior $p=\mu_0(\omega_R)<1$ close to $1$, Markov perfect equilibria of the $\delta$-discounted game exist and
--   $$\underline U^M(\delta,p)\le V_*(\delta)-\varepsilon .$$
--
--   For $\delta=1$ this is `ReputationExit.theorem_1_converse_separating`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 1 (Converse), first case, p. 32, and Appendix B.3 (Definition B.1, Theorem 3), pp. 41-42; with the added gap hypothesis

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Filter Set Topology

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), first case (p. 32), at a fixed discount factor (Appendix B.3), with the gap `\bar V_0(δ) < V_*(δ)`. -/
theorem theorem_1_converse_separating_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hfail0 : ∀ r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero),
      G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ) <
        G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ))
    (hhold1 : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) ≤
        G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ))
    (hgap : G.toEnv.upperStatic δ < G.toEnv.lowerStackelberg δ) :
    ∃ ε > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs cstar δ p).Nonempty ∧
      G.toEnv.lowerMarkov cstar δ p ≤ G.toEnv.lowerStackelberg δ - ε := by sorry

end ReputationExit
