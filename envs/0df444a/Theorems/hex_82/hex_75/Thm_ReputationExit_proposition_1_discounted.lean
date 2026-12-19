-- Prove2me | Theorems.hex_82.hex_75.Thm_ReputationExit_proposition_1_discounted
-- name    : ReputationExit.proposition_1_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:06:09.837909+00:00
-- url     : https://prove2.me/theorems/8275f049-ab59-5584-a0d7-b2017ed44bf6
-- title:
--   Proposition 1 at a fixed discount factor: folk theorem under complete information
-- statement:
--   This is **Proposition 1** (folk theorem under complete information) of Luo, *Reputation in the Shadow of Exit*, at an arbitrary fixed discount factor $\delta\in(0,1]$ (the discounted model of Appendix B.3).
--
--   Suppose the long-run player is known to be rational, $\mu_0(\omega_R)=1$. Let $G$ be a stage game satisfying the standing assumptions and Assumption 1, and fix $\delta\in(0,1]$. Let $\bar c$ be an upper Stackelberg action at $\delta$ with upper Stackelberg payoff $V^*(\delta)$. Let $\underline V_0(\delta)$ and $\bar V_0(\delta)$ be the lowest and highest static Nash payoffs at $0$.
--
--   Assume $\bar c$-incentive compatibility holds strictly at $\delta$: for every $\beta\in[0,1]$ and every $\alpha\in N(\beta\bar c)$,
--   $$f(\alpha,0)\big[v(\alpha,0)+\delta\,\bar V_0(\delta)\big]<f(\alpha,\bar c)\big[v(\alpha,\bar c)+\delta\,V^*(\delta)\big].$$
--   Here $f(\alpha,c)[v(\alpha,c)+\delta W]$ abbreviates $\mathbb E_\alpha[f\,v]+\delta\,\mathbb E_\alpha[f]\,W$.
--
--   Then sequential equilibria exist, and
--   $$[\underline V_0(\delta),\,V^*(\delta)]\subseteq[\underline U(\delta),\,\bar U(\delta)],$$
--   where $\underline U(\delta)$ and $\bar U(\delta)$ are the infimum and supremum of the rational type's sequential-equilibrium payoffs.
--
--   At $\delta=1$ this is the milestone [proposition_1_v2](p2m:theorem/fd2e7d97-7d44-5c61-8ecd-ab381c69d24a). The paper states the result for the undiscounted game; Appendix B.3 extends the model to discounting.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 1 , p. 12 (proof in Appendix), and Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Proposition 1, p. 12, at a fixed discount factor (Appendix B.3). -/
theorem proposition_1_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C) (cbar : G.toEnv.C)
    (hcbar : G.toEnv.IsUpperStackelbergAction δ cbar)
    (hic : G.toEnv.StrictICAt δ cbar (G.toEnv.upperStackelberg δ)) :
    (G.toEnv.seqPayoffs cstar δ 1).Nonempty ∧
      Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStackelberg δ) ⊆
        Set.Icc (G.toEnv.lowerSeq cstar δ 1) (G.toEnv.upperSeq cstar δ 1) := by sorry

end ReputationExit
