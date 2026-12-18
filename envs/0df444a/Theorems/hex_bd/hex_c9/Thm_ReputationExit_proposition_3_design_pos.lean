-- Prove2me | Theorems.hex_bd.hex_c9.Thm_ReputationExit_proposition_3_design_pos
-- name    : ReputationExit.proposition_3_design_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:27:38.062035+00:00
-- url     : https://prove2.me/theorems/bdc9f2ce-6a1d-5360-9b7f-85b3b30038ef
-- title:
--   Proposition 3, design of the exit probability, countable $C$ with $v(\cdot,\hat c)>0$ on the supports of $N(\hat c)$
-- statement:
--   Fix primitives $(C,u,v,\rho)$ satisfying the standing assumptions, with $C\subseteq\mathbb R$ countable and $0\in C$, and the hypotheses of Proposition 3:
--
--   1. $0$ is the unique maximizer of $c\mapsto v(a,c)$ for every pure short-run profile $a$;
--   2. for some $\hat c\in C$ the closed sets $K_0=\overline{\bigcup_{\alpha\in N(0)}\operatorname{supp}\alpha}$ and $K_{\hat c}=\overline{\bigcup_{\alpha\in N(\hat c)}\operatorname{supp}\alpha}$ are disjoint, and $\inf_{\alpha\in N(\hat c)}\mathbb E_\alpha v(\cdot,\hat c)>0$;
--   3. in addition, $v(a,\hat c)>0$ for every $a\in K_{\hat c}$.
--
--   Then for all $M,\varepsilon>0$ there are $\xi>0$, a survival function $f'$ and an action $c^*\in C$ such that the game $G'$ with survival $f'$ has the following properties:
--
--   - $f'$ is continuous with values in $(0,1-\xi]$, and Assumption 1 holds;
--   - $c^*$ is a lower Stackelberg action of $G'$, it is strictly incentive compatible, and $V_*\ge M$;
--   - for every $\varepsilon'>\varepsilon$ and all sufficiently small $\beta>0$, every $\alpha\in N(\beta c^*)$ satisfies
--   $$f'(\alpha,0)\,v(\alpha,0)+f'(\alpha,0)\,V_*\ <\ \varepsilon'.$$
--
--   This is the design step of Proposition 3 for countably infinite $C$. The source takes the existence of a lower Stackelberg action for granted (footnote 11), which can fail for infinite $C$; hypothesis 3 is a sufficient condition under which the action can be exhibited. It holds automatically when there is a single short-run player, since then every point of $K_{\hat c}$ is a pure equilibrium.
--
--   **Formalization Note** Hypothesis 3 is not in the source; it is added to guarantee that a maximizer exists in the countable case. Compare [the finite version](p2m:theorem/374165b4-2f02-537c-b542-11de2e6cd30a).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 3, Appendix pp. 28-29 (first paragraph: construction of f, choice of xi and rho; limit sup F(alpha)(vbar+V_*) -> rho(vbar+V_*)); footnote 11 p. 9

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

namespace ReputationExit

open Filter Set Topology

theorem proposition_3_design_pos {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)))
    (hvpos : ∀ a ∈ closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support),
      0 < G.v a chat) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        ∀ ε' > ε, ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ α ∈ G'.toEnv.resp (G'.toEnv.binary β cstar),
          G'.toEnv.pay α G'.toEnv.zero +
            G'.toEnv.surv α G'.toEnv.zero * G'.toEnv.lowerStackelberg 1 < ε' := by sorry

end ReputationExit
