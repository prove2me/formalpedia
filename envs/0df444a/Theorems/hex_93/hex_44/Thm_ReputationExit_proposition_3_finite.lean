-- Prove2me | Theorems.hex_93.hex_44.Thm_ReputationExit_proposition_3_finite
-- name    : ReputationExit.proposition_3_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:12:05.514475+00:00
-- url     : https://prove2.me/theorems/93442572-8323-5066-b0bf-67bbf529af67
-- title:
--   Proposition 3 (Anti-Commitment) for a finite action set
-- statement:
--   This is Proposition 3 (Anti-Commitment) of the source for a **finite** set $C$ of long-run actions.
--
--   Fix primitives $(C,u,v,\rho)$ satisfying the standing assumptions, with $C$ finite and $0\in C$, such that:
--
--   1. $\{0\}=\arg\max_{c\in C}v(a,c)$ for every pure short-run profile $a$;
--   2. for some $\hat c\in C$, the closures of $\bigcup_{\alpha\in N(0)}\operatorname{supp}\alpha$ and $\bigcup_{\alpha\in N(\hat c)}\operatorname{supp}\alpha$ are disjoint, and $\inf_{\alpha\in N(\hat c)}\mathbb E_\alpha v(\cdot,\hat c)>0$.
--
--   Then for all $M,\varepsilon>0$ there exist $\xi>0$, a survival function $f$ and a lower Stackelberg action $c^*$ with the following properties:
--
--   - $f$ is continuous with values in $(0,1-\xi]$, Assumption 1 holds, and $c^*$ is strictly incentive compatible;
--   - for every prior $p=\mu_0(\omega_R)\in(0,1)$, sequential equilibria exist and
--   $$\overline U\ \ge\ V_*\ \ge\ M;$$
--   - the worst sequential-equilibrium payoff becomes small as the prior on the rational type tends to one:
--   $$\limsup_{\mu_0(\omega_R)\to1}\underline U\ \le\ \varepsilon .$$
--
--   The proposition shows that, without restrictions on the exit probability, reputation effects in general sequential equilibrium are indeterminate: high payoffs at least $M$ and payoffs close to $0$ coexist when the long-run player is almost surely rational.
--
--   **Formalization Note** The hypothesis that $C$ is finite guarantees that a lower Stackelberg action exists, which the source assumes (footnote 11, p. 9). The limsup statement is expressed as: for every $\varepsilon'>\varepsilon$, for all $p$ close enough to $1$ from below, $\underline U(p)<\varepsilon'$, and sequential equilibria exist.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 3 (Anti-Commitment), pp. 12-13; proof in the Appendix, pp. 28-29; footnote 11 p. 9 (existence of a Stackelberg action)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

namespace ReputationExit

open Filter Set Topology

theorem proposition_3_finite {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)))
    (hfin : G.C.Finite) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        -- (1) \bar U ≥ V_* ≥ M
        (∀ p ∈ Set.Ioo (0 : ℝ) 1, (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
          G'.toEnv.lowerStackelberg 1 ≤ G'.toEnv.upperSeq cstar 1 p) ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        -- (2) limsup_{μ₀(ω_R) → 1} \underline U ≤ ε
        ∀ ε' > ε, ∀ᶠ p in 𝓝[<] (1 : ℝ),
          (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧ G'.toEnv.lowerSeq cstar 1 p < ε' := by sorry

end ReputationExit
