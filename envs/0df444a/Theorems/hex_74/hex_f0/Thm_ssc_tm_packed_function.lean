-- Prove2me | Theorems.hex_74.hex_f0.Thm_ssc_tm_packed_function
-- name    : ssc_tm_packed_function
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:56.200987+00:00
-- url     : https://prove2.me/theorems/74f01d5c-32bc-5f02-aed2-c651f56b7bfc
-- title:
--   Compile a function on a packed store
-- statement:
--   A single four-symbol deterministic TM implements any verified polynomial word routine on a self-delimiting list of inputs.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_6e.hex_70.Def_SscWordInputs
import Definitions.hex_26.hex_2a.Def_SscWordBounded
import Definitions.hex_1c.hex_11.Def_SscPackingScore

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem ssc_tm_packed_function {n : ℕ} {f : Store n→List Bool} (F : Routine f) :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ s : Store n,
      let word := (packed s).map Ssc.bit
      ∃t≤(word.length+2)^D,HaltsUsing M word (fun out=>out=f s) t ((word.length+2)^D) := by sorry
