-- Prove2me | Theorems.hex_87.hex_8e.Thm_ssc_tm_copy_past_prefix
-- name    : ssc_tm_copy_past_prefix
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:52.314513+00:00
-- url     : https://prove2.me/theorems/878e1e8f-a3a8-5bf2-90b2-887e1435aca0
-- title:
--   Copying an input across a nonblank padding word on one tape
-- statement:
--   For a nonblank spacer of length h, the copy machine appends a source of length n after the spacer, preserves the original and both outside contexts, and halts after exactly n(2(n+h)+6)+1 transitions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, D.1, protected vertex calls

import Definitions.hex_95.hex_4a.Def_SscCopy

theorem ssc_tm_copy_past_prefix (word pad left right : List Ssc.Symbol) (base : ℤ)
    (nonblank : Ssc.Symbol.blank∉word) (clean : Ssc.Symbol.blank∉pad) :
    let n := word.length
    let h := pad.length
    let done := Ssc.copyCfg 8 .blank (.blank::word.reverse++left) (pad++word++right) (base+n+1)
    Ssc.Segment Ssc.copyMachine base (base+2*n+h+1)
      (Ssc.copyCfg 0 .blank left (word++ .blank::pad++List.replicate n .blank++right) base)
      (n*(2*(n+h)+6)+1) done ∧ Turing.TM0.step Ssc.copyMachine done.1=none := by sorry
