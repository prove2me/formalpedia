-- Prove2me | Theorems.hex_d0.hex_ae.Thm_MixedPB_represented_voters_monotone_submodular
-- name    : MixedPB.represented_voters_monotone_submodular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:28:37.958894+00:00
-- url     : https://prove2.me/theorems/d0ae910f-0a2e-58a7-b405-78bf15e8cd2e
-- title:
--   Represented voters form a monotone submodular set function
-- statement:
--   The set of represented voters is a monotone, union-preserving, submodular set function.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ and approval sets $A_i$. For a set $S$ of projects write
--
--   $$
--   \mathrm{rep}(S)=\{\,i\in N : A_i\cap S\neq\emptyset\,\}
--   $$
--
--   for the voters with non-zero satisfaction (Definition 16 uses $|\mathrm{rep}(S)|/n$ as the representation measure). Then for all project sets $S,T$ and every project $p$:
--
--   1. **Monotonicity:** if $S\subseteq T$ then $\mathrm{rep}(S)\subseteq\mathrm{rep}(T)$.
--   2. **Unions:** $\mathrm{rep}(S\cup T)=\mathrm{rep}(S)\cup\mathrm{rep}(T)$.
--   3. **Submodularity:**
--   $$
--   |\mathrm{rep}(S\cup T)|+|\mathrm{rep}(S\cap T)|\le|\mathrm{rep}(S)|+|\mathrm{rep}(T)| .
--   $$
--   4. **Diminishing returns:** if $S\subseteq T$ then
--   $$
--   |\mathrm{rep}(T\cup\{p\})|-|\mathrm{rep}(T)|\le|\mathrm{rep}(S\cup\{p\})|-|\mathrm{rep}(S)| .
--   $$
--
--   These are the structural facts behind the greedy coverage guarantees for GreedyCC (Appendix E): adding a project to a larger outcome never represents more new voters than adding it to a smaller one.
--
--   **Formalization Note** Item 4 is stated additively over $\mathbb N$ to avoid truncated subtraction: $|\mathrm{rep}(T\cup\{p\})|+|\mathrm{rep}(S)|\le|\mathrm{rep}(S\cup\{p\})|+|\mathrm{rep}(T)|$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 16 (Appendix G.5 representation measure) and Appendix E (GreedyCC); standard coverage submodularity (Nemhauser-Wolsey-Fisher 1978)

import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem represented_voters_monotone_submodular {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    (∀ S T : Finset P, S ⊆ T → representedVoters I S ⊆ representedVoters I T) ∧
    (∀ S T : Finset P, representedVoters I (S ∪ T) = representedVoters I S ∪ representedVoters I T) ∧
    (∀ S T : Finset P,
      (representedVoters I (S ∪ T)).card + (representedVoters I (S ∩ T)).card ≤
        (representedVoters I S).card + (representedVoters I T).card) ∧
    (∀ (S T : Finset P) (p : P), S ⊆ T →
      (representedVoters I (insert p T)).card + (representedVoters I S).card ≤
        (representedVoters I (insert p S)).card + (representedVoters I T).card) := by sorry

end MixedPB
