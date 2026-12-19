-- Prove2me | Theorems.hex_4d.hex_e2.Thm_MixedPB_multiwinner_greedy_efficient
-- name    : MixedPB.multiwinner_greedy_efficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:11:01.078229+00:00
-- url     : https://prove2.me/theorems/4de23691-0526-5e64-a1eb-19036b46659f
-- title:
--   Multiwinner: Greedy is efficient (utilitarian ratio 1)
-- statement:
--   **In multiwinner instances Greedy is efficient.**
--
--   Let $I$ be a multiwinner instance (every project costs $1$), and let $P_0$ be an outcome of Greedy, standard or with early stopping and with arbitrary tie-breaking, started from the empty set with budget $B_G$. Then $P_0$ maximizes utilitarian welfare among all outcomes affordable with budget $B_G$:
--
--   $$
--   uw(Q)\le uw(P_0)\qquad\text{for every } Q\subseteq P \text{ with } c(Q)\le B_G ,
--   $$
--
--   where $uw(S)=\sum_{i\in N} c(A_i\cap S)=\sum_{p\in S}|N_p|$ under cost satisfaction.
--
--   This is the claim in Section 7.1 that in the multiwinner setting "Greedy always selects an efficient outcome, achieving a utilitarian ratio of 1". It strengthens Proposition 2 (efficiency up to one project) in this special case.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 7.1, PDF p. 17: "Greedy always selects an efficient outcome, achieving a utilitarian ratio of 1" (multiwinner instances), with Definition 2 (utilitarian ratio).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner

set_option autoImplicit false

namespace MixedPB

theorem multiwinner_greedy_efficient {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant) (B_G : ℝ)
    (P₀ : Finset P) (hG : IsGreedyOutcome I v B_G ∅ P₀) :
    ∀ Q : Finset P, FeasibleAt I B_G Q → welfare I Q ≤ welfare I P₀ := by sorry

end MixedPB
