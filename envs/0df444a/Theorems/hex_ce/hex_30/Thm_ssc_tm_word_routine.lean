-- Prove2me | Theorems.hex_ce.hex_30.Thm_ssc_tm_word_routine
-- name    : ssc_tm_word_routine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:50.52494+00:00
-- url     : https://prove2.me/theorems/ce307a99-375a-52c3-8d99-ec50d2be8075
-- title:
--   Compile verified word procedures to one finite TM
-- statement:
--   For every verified word-register procedure one fixed TM reads the raw input, computes its first output word and halts. The explicit transition bound includes the input conversion and the complete simulation. For a polynomial instruction bound the tape space and transition count are polynomial in the input length.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, single-tape implementations of subroutines

import Definitions.hex_bd.hex_c3.Def_SscWordCode

open Ssc Ssc.WordCode Ssc.StackCode

theorem ssc_tm_word_routine {k : ℕ} (routine : Proc (k+1)) :
    ∃ (q : ℕ) (M : Machine q), ∀ word : List Symbol, Symbol.blank∉word →
      let s := initialBanks k word
      let n := word.length
      let T := routine.bound s+1
      let B := 2*n+(k+4)+T
      ∃ t ≤ 3*n*(n+1)+8*n+3*(k+3)+8+8*(B+1)*T,
        HaltsUsing M word (fun out => out = routine.result s 0) t (2*n+B+3) := by sorry
