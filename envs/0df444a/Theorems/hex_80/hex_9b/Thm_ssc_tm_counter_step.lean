-- Prove2me | Theorems.hex_80.hex_9b.Thm_ssc_tm_counter_step
-- name    : ssc_tm_counter_step
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:14.199197+00:00
-- url     : https://prove2.me/theorems/809baa3a-8fb7-5551-839d-ee9d77fc9afe
-- title:
--   Exact transition count for binary assignment enumeration on one tape
-- statement:
--   A concrete five-state TM increments a delimited little-endian word in exactly 3k+4 transitions when k initial bits are ones. On the all-ones word it halts after 2k+1 transitions. Its head stays between the two separators.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, binary subset enumeration subroutine

import Definitions.hex_9b.hex_b7.Def_SscCounter

theorem ssc_tm_counter_step (k : ℕ) :
    (∀ tail : List Bool, let n := k+1+tail.length
      Ssc.Segment Ssc.assignmentCounter 0 (n+1)
        (Ssc.counterVisit (List.replicate k true ++ false::tail)) (3*k+4)
        (Ssc.counterVisit (List.replicate k false ++ true::tail))) ∧
    let last := Ssc.counterCfg 2 (List.replicate k .zero++[.sep]) [.sep] (k+1)
    Ssc.Segment Ssc.assignmentCounter 0 (k+1) (Ssc.counterVisit (List.replicate k true))
      (2*k+1) last ∧ Turing.TM0.step Ssc.assignmentCounter last.1 = none := by sorry
