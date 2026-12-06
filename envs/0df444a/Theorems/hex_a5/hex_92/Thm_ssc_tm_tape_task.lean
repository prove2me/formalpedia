-- Prove2me | Theorems.hex_a5.hex_92.Thm_ssc_tm_tape_task
-- name    : ssc_tm_tape_task
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:17.110067+00:00
-- url     : https://prove2.me/theorems/a59279f1-0d72-5ca5-a73a-69a2ee962b20
-- title:
--   Single-tape realization of word programs
-- statement:
--   Compile a finite-stack word program into a four-symbol one-tape TM, preserving polynomial space and the exponential factor in its transition count.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, single-tape simulation

import Definitions.hex_66.hex_5f.Def_SscTapeTaskWord
open Ssc Ssc.WordCode Ssc.TapeTask Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

theorem ssc_tm_tape_task (P : TapeTask.Program) (d : ℕ) :
    ∃q,∃M : Machine q,∃D,∀ (w : List Symbol) (B k : ℕ) (out : List Bool),2≤B → w.length≤B →
    Symbol.blank∉w → Executes P d B (2^k) (threeWords (w.flatMap symbolBits) [] []) (threeWords out [] []) →
    ∃t≤B^D*2^k,HaltsUsing M w (fun bits=>bits=out) t (B^D) := by sorry
