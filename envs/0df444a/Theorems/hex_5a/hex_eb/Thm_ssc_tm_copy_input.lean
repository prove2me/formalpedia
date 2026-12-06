-- Prove2me | Theorems.hex_5a.hex_eb.Thm_ssc_tm_copy_input
-- name    : ssc_tm_copy_input
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:54.307177+00:00
-- url     : https://prove2.me/theorems/5aebe68e-9c88-558b-9a03-e9d1baafeb22
-- title:
--   Initialization and exact cost of copying at the actual TM input
-- statement:
--   On the standard initial configuration, with an unallocated blank tape after the input, the fixed TM halts on a literal copy in exactly n(2n+6)+1 transitions and every visited head position lies between 0 and 2n+1.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, TM input-duplication subroutine

import Definitions.hex_95.hex_4a.Def_SscCopy

theorem ssc_tm_copy_input (word : List Ssc.Symbol) (nonblank : Ssc.Symbol.blank∉word) :
    let n := word.length
    let done := Ssc.copyCfg 8 .blank (.blank::word.reverse) word (n+1)
    let time := n*(2*n+6)+1
    Ssc.after Ssc.copyMachine word time=some done ∧ Turing.TM0.step Ssc.copyMachine done.1=none ∧
      ∀ j ≤ time, ∀ c pos, Ssc.after Ssc.copyMachine word j=some (c,pos) → 0≤pos ∧ pos≤2*n+1 := by sorry
