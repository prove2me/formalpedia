-- Prove2me | Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function
-- name    : ssc_tm_binary_function
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:18.698974+00:00
-- url     : https://prove2.me/theorems/6023360d-6dd9-5c39-98b2-0e3c3818db32
-- title:
--   Binary functions on a single-tape Turing machine
-- statement:
--   A polynomial word routine on binary data compiles to a single four-symbol Turing machine with polynomial time and space, including the input conversion.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_bb.hex_69.Def_SscWordArguments
import Definitions.hex_17.hex_0d.Def_SscBinaryInput

open Ssc Ssc.WordCode Ssc.WordCode.WordProcedure Ssc.WordCode.WordFunction Ssc.StackCode

theorem ssc_tm_binary_function {f : List Bool→List Bool} (F : Routine (fun s : Store 1=>f (s 0))) :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧ ∀x : List Bool,
      let input := x.map Ssc.bit
      let N := input.length+2
      ∃ t≤N^D,HaltsUsing M input (fun y=>y=f x) t (N^D) := by sorry
