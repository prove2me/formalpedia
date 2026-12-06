-- Prove2me | Theorems.hex_64.hex_b9.Thm_ssc_tm_encoded_function
-- name    : ssc_tm_encoded_function
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:39.025764+00:00
-- url     : https://prove2.me/theorems/64b98744-025a-5141-88d5-cd3e12020c54
-- title:
--   Polynomial word computation on externally encoded symbols
-- statement:
--   Compiles a word routine into a deterministic single-tape machine for a symbol input, including the separators used for networks and graph instances.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_97.hex_1b.Def_SscWordFunction

open Ssc Ssc.WordCode Ssc.WordCode.WordProcedure Ssc.WordCode.WordFunction Ssc.StackCode

theorem ssc_tm_encoded_function {f : List Bool→List Bool} (F : Routine (fun s : Store 1=>f (s 0))) :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧ ∀x : List Symbol,Symbol.blank∉x →
      let N := x.length+2
      ∃ t≤N^D,HaltsUsing M x (fun y=>y=f (x.flatMap symbolBits)) t (N^D) := by sorry
