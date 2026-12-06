-- Prove2me | Theorems.hex_c1.hex_15.Thm_ssc_tm_sequence
-- name    : ssc_tm_sequence
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.933335+00:00
-- url     : https://prove2.me/theorems/c115ccca-7326-54ca-be35-cb69c3abc8e9
-- title:
--   Finite-state Turing machines compose with one transition and the same tape interval
-- statement:
--   Combine the transition tables of any two finite-control Mathlib TM0 machines. When the first halts, the second starts on exactly the same tape and head. Their bounded segments of lengths t and u compose into a segment of length t+1+u contained in the same interval; the final configuration halts whenever the second one does.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, TM composition for the time and space statements

import Definitions.hex_e3.hex_21.Def_SscPost

theorem ssc_tm_sequence {q r t u : ℕ} (M : Ssc.Machine q) (N : Ssc.Machine r)
    {lo hi pos : ℤ} {start : Ssc.Cfg q × ℤ} {c : Ssc.Cfg q} {w : Ssc.Cfg r × ℤ}
    (first : Ssc.Segment M lo hi start t (c,pos)) (halt : Turing.TM0.step M c = none)
    (second : Ssc.Segment N lo hi (⟨0,c.Tape⟩,pos) u w) :
    Ssc.Segment (Ssc.sequenceTM M N) lo hi (Ssc.liftPos (Ssc.firstLabel r) start)
      (t+1+u) (Ssc.liftPos (Ssc.secondLabel q) w) ∧
    (Turing.TM0.step N w.1 = none →
      Turing.TM0.step (Ssc.sequenceTM M N) (Ssc.liftPos (Ssc.secondLabel q) w).1 = none) := by sorry
