-- Prove2me | Theorems.hex_aa.hex_fd.Thm_PolyTimeMBLG_Monotone_Alg_core_polytime
-- name    : PolyTimeMBLG.Monotone.Alg.core_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:03.503383+00:00
-- url     : https://prove2.me/theorems/aafd55c6-a40e-5b0e-ae7c-9330dee49b96
-- title:
--   The generator's list implementation runs in polynomial time
-- statement:
--   The raw generator `core`, which takes the word length $n$ (in unary) and the list of printed words (each as a framed bit string) and returns the output word, is computable by a multi-tape Turing machine in time polynomial in the length of its input encoding.
--
--   This is the running-time half of Theorem 11: the set of maximal non-marked words has size polynomial in $n\cdot i$, and replaying the stream to recover how often each was output takes polynomial time.
--
--   **Formalization Note** Stated in the multi-tape Turing machine model of Complexitylib with input encoding `encPair encUnary (encList encBits)` and output encoding `encBits`.
-- source:
--   Jimenez, Kozachinskiy, Opazo, Polynomial-Time Mistake-Bounded Language Generation, STOC 2027 submission #402, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/402.pdf, Section 5, proof of Theorem 11, pp. 7-8 (running-time part, p. 8)

import Mathlib
import Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List

namespace PolyTimeMBLG.Monotone.Alg

open Turing.MultiTapeTM in
theorem core_polytime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => core p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by sorry

end PolyTimeMBLG.Monotone.Alg
