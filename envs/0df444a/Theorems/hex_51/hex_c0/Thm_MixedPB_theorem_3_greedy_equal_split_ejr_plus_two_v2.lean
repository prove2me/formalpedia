-- Prove2me | Theorems.hex_51.hex_c0.Thm_MixedPB_theorem_3_greedy_equal_split_ejr_plus_two_v2
-- name    : MixedPB.theorem_3_greedy_equal_split_ejr_plus_two_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:45:43.425481+00:00
-- url     : https://prove2.me/theorems/51c0d752-b52c-5d9c-8178-a1a698287930
-- title:
--   Theorem 3 — Greedy then Equal-Split MES guarantees EJR+ up to two projects (corrected: Greedy with early stopping)
-- statement:
--   A mixed rule run from an empty initial pre-selected set, with Greedy with early stopping (Section 3, PDF p. 6: Greedy terminates as soon as the most supported unselected project is not affordable) first and MES Equal-Split second, has a final output satisfying $\alpha_{Equal-Split}$-budget EJR+ for every pair of commonly approved unselected projects; arbitrary later rules remain allowed.
--
--   Differences from the source:
--   - reading: the mixed rule's initial set is unstated → it is empty; reason: the proof and Table 2 identify the MES pre-selected set as exactly Greedy's output, excluding nonempty initial sets.
--   - reading: voter groups → nonempty voter groups; reason: avoids the unsatisfiable empty-group reading.
--   - encoding: “up to any two projects” → sets of exactly two projects; reason: this is Definition 8 with $k=2$.
--   - correction: "Greedy" → Greedy with early stopping; reason: with standard Greedy the statement fails, because Greedy can select a less supported project after skipping an unaffordable one and a single voter of the group can carry all of that spending, while the proof in Appendix A.2 bounds it only in aggregate. With early stopping every pre-selected project has at least as many supporters as every unselected project.
--
--   **Formalization Note.** This statement supersedes `MixedPB.theorem_3_greedy_equal_split_ejr_plus_two`, which was disproved for standard Greedy. Only the Greedy variant is changed.
-- source:
--   arXiv:2606.23320v2, Theorem 3, PDF p. 12

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

/-- Theorem 3, PDF p. 12.  The mixed input is explicitly empty, Greedy is first,
MES_Equal-Split is second, and arbitrary later rules are retained.

**Correction to the source.** The source states the theorem for "Greedy". With the standard
Greedy rule the statement fails: after skipping a well-supported unaffordable project, Greedy may
select a project with fewer supporters, and one member of a voter group can carry all of that
spending, which the aggregate bound in the proof (Appendix A.2) does not control. This version
takes the first rule to be Greedy with early stopping (Section 3, PDF p. 6), under which every
pre-selected project has at least as many supporters as every unselected one. It supersedes
`MixedPB.theorem_3_greedy_equal_split_ejr_plus_two`. -/
theorem theorem_3_greedy_equal_split_ejr_plus_two_v2
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
      (B_G :: B_MES :: laterBudgets) ∅ final)
    (hgreedyRule : GreedyR I B_G ∅ = pre)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlusK I αE 2 final := by sorry

end MixedPB
