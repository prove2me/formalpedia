-- Prove2me | Theorems.hex_5a.hex_fe.Thm_MixedPB_exists_seq_phragmen_outcome
-- name    : MixedPB.exists_seq_phragmen_outcome
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:06:17.993487+00:00
-- url     : https://prove2.me/theorems/5afe8b78-885f-5168-9253-8df5fa0990ac
-- title:
--   Adapted Sequential Phragmén always has a feasible exhaustive outcome
-- statement:
--   The [adapted Sequential Phragmén rule](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219) of Appendix E is well defined: on every input it produces an outcome.
--
--   Let $I$ be a PB instance, $B\in\mathbb R$ a budget, $P_0\subseteq P$ a set of pre-selected projects, and $(\pi_i)_{i\in N}$ arbitrary initial voter loads, for example the stage-(1) payments of a pre-allocation method. Then there is an outcome $P^*$ of adapted Sequential Phragmén on $(I,B,\pi,P_0)$ such that:
--
--   1. $P_0\subseteq P^*$;
--   2. $P^*$ is exhaustive at $B$: $B<c(P^*)+c(p)$ for every $p\notin P^*$;
--   3. if $c(P_0)\le B$, then $c(P^*)\le B$.
--
--   So, with arbitrary tie-breaking, adapted Sequential Phragmén always yields a feasible, exhaustive completion of a feasible pre-selected set. This makes it a valid component of the mixed rules compared empirically in Section 6.4 and Appendix G.5.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Sequential Phragmén' (finds the minimum value t ...; continues until an exhaustive outcome is reached)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

open MixedPB

namespace MixedPB

theorem exists_seq_phragmen_outcome {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (π : Fin n → ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsSeqPhragmenOutcome I B π P₀ Pstar ∧ P₀ ⊆ Pstar ∧ ExhaustiveAt I B Pstar ∧
      (costSet I P₀ ≤ B → costSet I Pstar ≤ B) := by sorry

end MixedPB
