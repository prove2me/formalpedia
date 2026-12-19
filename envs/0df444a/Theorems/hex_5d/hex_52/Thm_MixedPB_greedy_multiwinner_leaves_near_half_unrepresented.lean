-- Prove2me | Theorems.hex_5d.hex_52.Thm_MixedPB_greedy_multiwinner_leaves_near_half_unrepresented
-- name    : MixedPB.greedy_multiwinner_leaves_near_half_unrepresented
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:42:34.88267+00:00
-- url     : https://prove2.me/theorems/5d52910a-8eac-5587-9f4b-fcf9d629f16c
-- title:
--   Multiwinner Greedy can leave $s$ of $2s+1$ voters unrepresented
-- statement:
--   In multiwinner instances, (standard) Greedy can leave a cohesive group of almost half of the voters completely unrepresented. In particular it violates justified representation (JR) for every committee size $k\ge3$.
--
--   Let $s\ge1$ and $k\ge3$ be integers. There is a multiwinner instance with $n=2s+1$ voters, unit project costs and budget $B=k$ (committee size $k$) such that Greedy has an outcome, and every Greedy outcome $Q$ admits a voter group $N'$ with:
--
--   1. $|N'|=s$, so $N'$ contains all but $s+1$ of the $2s+1$ voters;
--   2. $N'$ is large enough to deserve a project under JR: $|N'|\ge \dfrac nB$, i.e. $2s+1\le s\,k$;
--   3. the members of $N'$ approve a common project that is not selected;
--   4. no member of $N'$ is represented: $A_i\cap Q=\emptyset$ for all $i\in N'$.
--
--   In the witness, a majority of $s+1$ voters approve $k$ projects, and the remaining $s$ voters approve one further project. Greedy (approval voting) fills all $k$ seats with the majority's projects, each of which has $s+1>s$ supporters.
--
--   This is the multiwinner face of [Greedy failing α-budget JR for every α](p2m:theorem/f6d112e2-3029-59d8-84a5-911d69b7c828). It is the reason the paper mixes Greedy with a proportional rule.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy), Section 7.1 (Multiwinner Voting); JR as in Aziz et al. 2017 (approval voting fails JR)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_multiwinner_leaves_near_half_unrepresented (s k : ℕ) (hs : 1 ≤ s) (hk : 3 ≤ k) :
    ∃ I : Instance (2 * s + 1) (Fin (k + 1)),
      (∀ p, I.cost p = 1) ∧ I.budget = k ∧
      (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q →
        ∃ N' : Finset (Fin (2 * s + 1)),
          N'.card = s ∧ ((2 * s + 1 : ℕ) : ℝ) ≤ N'.card * I.budget ∧
          (commonApproved I N' \ Q).Nonempty ∧ ∀ i ∈ N', I.approvals i ∩ Q = ∅ := by sorry

end MixedPB
