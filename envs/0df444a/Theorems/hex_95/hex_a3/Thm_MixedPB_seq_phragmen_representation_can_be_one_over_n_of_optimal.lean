-- Prove2me | Theorems.hex_95.hex_a3.Thm_MixedPB_seq_phragmen_representation_can_be_one_over_n_of_optimal
-- name    : MixedPB.seq_phragmen_representation_can_be_one_over_n_of_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:27:38.728485+00:00
-- url     : https://prove2.me/theorems/95a357c1-e608-5f08-bec7-515704d7c87b
-- title:
--   Sequential Phragmén can represent only one voter
-- statement:
--   Sequential Phragmén can perform as badly as possible on the represented-voters measure (Definition 16). For every $n\ge1$ it may represent a single voter, even though one affordable project would represent everybody.
--
--   For every number of voters $n\ge1$, there is an instance $I$ with budget $B$ with the following properties.
--   1. Sequential Phragmén, started from $\emptyset$ with zero loads, has an outcome.
--   2. Every such outcome $Q$ represents exactly one voter, that is, $|\{i : A_i\cap Q\neq\emptyset\}|=1$.
--   3. Some set $S$ with $c(S)\le B$ represents every voter.
--
--   So the fraction of represented voters achieved by Sequential Phragmén can be as low as $1/n$ of the optimum. Phragmén buys projects in order of how fast their supporters earn the cost, which favours a cheap niche project over an expensive consensus project. Buying the niche project can make the consensus project unaffordable. Greedy-CC behaves the same way (`greedy_cc_representation_can_be_one_over_n_of_optimal`). This motivates the Greedy-CC guarantee under unit costs, and explains why the paper uses representation as a separate measure in its experiments.
--
--   **Formalization Note** The witness has budget $1$ and two projects. Project $y$ costs $1$ and is approved by all voters. Project $a$ costs $1/(2n)$ and is approved by voter $1$. The outcome is always $\{a\}$, while $\{y\}$ is affordable and represents everybody.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmén) and Definition 16 (fraction of represented voters); companion of greedy_cc_representation_can_be_one_over_n_of_optimal.

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_representation_can_be_one_over_n_of_optimal (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      (∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → (representedVoters I Q).card = 1) ∧
      ∃ S : Finset (Fin m), costSet I S ≤ I.budget ∧ representedVoters I S = Finset.univ := by sorry

end MixedPB
