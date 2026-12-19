-- Prove2me | Theorems.hex_5b.hex_40.Thm_ReputationExit_assumption_1_mixed_dominance
-- name    : ReputationExit.assumption_1_mixed_dominance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:27:00.927872+00:00
-- url     : https://prove2.me/theorems/5b40d975-573f-5558-8fc3-e2d5e0d93234
-- title:
--   Assumption 1 gives strict dominance of $0$ against mixed profiles; static Nash play is $0$
-- statement:
--   This makes precise the discussion of Assumption 1 in Section 2.1 of Luo, *Reputation in the Shadow of Exit* (p. 8). Assumption 1 requires that for every pure short-run profile $a$ and every $m\ge0$,
--   $$\{0\}=\operatorname*{argmax}_{c\in C}f(a,c)\big[v(a,c)+m\big]=\operatorname*{argmax}_{c\in C}v(a,c).$$
--   The source comments: "The first part of the assumption is a dominance requirement … In particular, when $m=0$, it implies the set of one-shot Nash payoffs attainable in the one-shot game can be represented as $\{f(\alpha,0)v(\alpha,0)\}_{\alpha\in N(0)}$ … When $m>0$, Assumption 1 says that $0$ remains optimal even when there is continuation value in the future."
--
--   Let $G$ be a stage game satisfying the standing assumptions, with nonempty action sets, and satisfying Assumption 1. For a mixed short-run profile $\alpha$, write
--   $$f(\alpha,c)\big[v(\alpha,c)+m\big]=\mathbb E_{a\sim\alpha}\big[f(a,c)v(a,c)\big]+\mathbb E_{a\sim\alpha}\big[f(a,c)\big]\,m .$$
--   Then:
--
--   1. **Strict dominance against mixed profiles.** For every mixed profile $\alpha$, every $m\ge0$ and every $c\in C$ with $c\neq0$,
--   $$f(\alpha,c)\big[v(\alpha,c)+m\big]<f(\alpha,0)\big[v(\alpha,0)+m\big].$$
--   2. **Static Nash play.** If a long-run lottery $\gamma\in\Delta(C)$ is a stage-game best reply to some $\alpha$, i.e. every action in its support maximizes the expected flow payoff $f(\alpha,\cdot)v(\alpha,\cdot)$, then $\gamma$ is the point mass at $0$.
--
--   In particular, in every one-shot Nash equilibrium $(\gamma,\alpha)$ the long-run player plays $0$, so $\alpha\in N(0)$ and the long-run payoff is $f(\alpha,0)v(\alpha,0)$. This is the representation the source states.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 2.1, Assumption 1 and the discussion following it, p. 8

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Section 2.1, p. 8: Assumption 1 "is a dominance requirement"; "when m = 0, it implies the set of one-shot Nash payoffs ... can be represented as {f(α,0)v(α,0)}_{α∈N(0)}". -/
theorem assumption_1_mixed_dominance {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)] (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) :
    (∀ (α : MixedProfile A) (m : ℝ), 0 ≤ m → ∀ c : G.toEnv.C, c ≠ G.toEnv.zero →
      G.toEnv.pay α c + G.toEnv.surv α c * m <
        G.toEnv.pay α G.toEnv.zero + G.toEnv.surv α G.toEnv.zero * m) ∧
    (∀ (α : MixedProfile A) (γ : PMF G.toEnv.C),
      (∀ c ∈ γ.support, ∀ d, G.toEnv.pay α d ≤ G.toEnv.pay α c) → γ = PMF.pure G.toEnv.zero) := by sorry

end ReputationExit
