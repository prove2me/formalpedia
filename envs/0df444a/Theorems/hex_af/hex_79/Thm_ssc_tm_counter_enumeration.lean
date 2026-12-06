-- Prove2me | Theorems.hex_af.hex_79.Thm_ssc_tm_counter_enumeration
-- name    : ssc_tm_counter_enumeration
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.066774+00:00
-- url     : https://prove2.me/theorems/af79ad76-5687-50f8-8f83-cc690d3c69f9
-- title:
--   Single-tape traversal of every Boolean assignment with time and space bounds
-- statement:
--   From n zero bits a fixed deterministic TM visits every length-n Boolean assignment in its marked state. It halts after at most (3n+4)2^n+1 transitions and visits an interval of only n+2 tape cells, including input and delimiters.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, binary subset enumeration subroutine

import Definitions.hex_9b.hex_b7.Def_SscCounter

theorem ssc_tm_counter_enumeration (n : ℕ) :
    (∀ xs : List Bool, xs.length=n →
      ∃ t ≤ 1+(3*n+4)*Ssc.bitsValue xs,
        Ssc.after Ssc.assignmentCounter (Ssc.counterInput n) t = some (Ssc.counterVisit xs)) ∧
    ∃ t ≤ (3*n+4)*2^n+1, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput n)
      (fun out => out=[]) t (n+2) := by sorry
