-- Prove2me | Theorems.hex_67.hex_00.Thm_MixedPB_greedy_cc_score_eq_represented_gain
-- name    : MixedPB.greedy_cc_score_eq_represented_gain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:44:05.38553+00:00
-- url     : https://prove2.me/theorems/67007993-991e-5878-a6f6-7a22a1637cfb
-- title:
--   GreedyCC score equals the gain in represented voters
-- statement:
--   The numerator of the **GreedyCC** selection score is exactly the increase in the number of represented voters.
--
--   Let $I=(B,P,A,c)$ be a participatory budgeting instance, let $P'\subseteq P$ be a partial outcome and let $p\in P$ be a project with supporter set $N_p$. Write
--
--   $$
--   R(S)=\{i\in N : A_i\cap S\neq\emptyset\}
--   $$
--
--   for the voters with non-zero satisfaction under $S$, as in Definition 16. Then
--
--   $$
--   |R(P'\cup\{p\})| \;=\; |R(P')| \;+\; |\{\,i\in N_p : A_i\cap P'=\emptyset\,\}|.
--   $$
--
--   GreedyCC (Appendix E) selects, given $P'$, a project $p\in P\setminus P'$ maximizing $|\{i\in N_p : A_i\cap P'=\emptyset\}|/c(p)$. By this identity it equivalently maximizes the gain in represented voters per unit cost, which is why GreedyCC "greedily minimizes the fraction of voters with zero satisfaction". The identity links GreedyCC to the representation measure of Definition 16 used in Appendix G.5.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix E, PDF p. 33 (Greedy Chamberlin-Courant: selects p maximizing |{i in N_p : A_i cap P' = empty}|/c(p)) and Appendix G.5, Definition 16

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

theorem greedy_cc_score_eq_represented_gain {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P' : Finset P) (p : P) :
    (Finset.univ.filter fun i => (I.approvals i ∩ insert p P').Nonempty).card =
      (Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty).card +
        ((supporters I p).filter fun i => I.approvals i ∩ P' = ∅).card := by sorry

end MixedPB
