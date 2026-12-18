-- Prove2me | Theorems.hex_6e.hex_ed.Thm_ReputationExit_nash_nonempty
-- name    : ReputationExit.nash_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:48:06.293492+00:00
-- url     : https://prove2.me/theorems/6eed1b80-248b-5b42-8a5d-cecd4e4907ee
-- title:
--   Existence of short-run Nash equilibrium: $N(\gamma)\neq\emptyset$
-- statement:
--   Let $n$ short-run players have nonempty compact metrizable action spaces $A_1,\dots,A_n$, each with its Borel $\sigma$-algebra. Let the long-run player's action set $C\subseteq\mathbb R$ carry the subspace topology. Suppose each short-run payoff $u_i : A\times C\to\mathbb R$, with $A=\prod_j A_j$, is continuous and bounded.
--
--   Then for every long-run mixed action $\gamma\in\Delta(C)$ the short-run Nash correspondence is nonempty:
--
--   $$
--   N(\gamma)=\Big\{\alpha\in\prod_i\Delta(A_i)\;:\;\operatorname{supp}(\alpha_i)\subseteq\arg\max_{a_i\in A_i}\ \mathbb E_{a_{-i}\sim\alpha_{-i}}\mathbb E_{c\sim\gamma}\big[u_i(a_i,a_{-i},c)\big]\ \text{ for all } i\Big\}\neq\emptyset .
--   $$
--
--   This is Glicksberg's existence theorem for the stage game of the reputation model. The paper uses it implicitly whenever it lets the short-run players "best reply with some $\alpha\in N(\beta c^*)$". Examples are the high- and low-payoff equilibria constructed in the proof of Proposition 3 and the existence of Markov equilibria. Mixed profiles carry the topology of weak convergence.
--
--   **Formalization Note** `G.nash γ` is the Nash correspondence of `Definitions.Def_ReputationExit_Model`. The boundedness hypothesis is the one in `StageGame.StandingUV`. The long-run payoff and survival primitives play no role.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 2.1 p. 7 (definition of N and its closed graph) and Proof of Proposition 3 p. 28-29 ("short-run players best reply with some alpha in N(beta c*)"); Glicksberg (1952), Proc. AMS 3(1):170-174.

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

namespace ReputationExit

theorem nash_nonempty {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : StageGame n A Y)
    (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2)
    (hB : ∃ B : ℝ, ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C) :
    (G.nash γ).Nonempty := by sorry

end ReputationExit
