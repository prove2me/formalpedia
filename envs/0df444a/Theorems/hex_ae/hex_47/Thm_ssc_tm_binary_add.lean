-- Prove2me | Theorems.hex_ae.hex_47.Thm_ssc_tm_binary_add
-- name    : ssc_tm_binary_add
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.532876+00:00
-- url     : https://prove2.me/theorems/ae471be3-b8ed-5b38-989c-d413c56413a1
-- title:
--   A single-tape modular adder with exact time, space and carry
-- statement:
--   For two n-bit lanes and an input carry, an eight-state TM writes the sum in the second lane and preserves the first. It reaches the terminating separator in exactly 3n transitions within 2n+1 successive cells and records the full overflow in its final state. The proof permits arbitrary surrounding tape contents.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A, modular addition on the tape

import Definitions.hex_48.hex_69.Def_SscArithmetic

theorem ssc_tm_binary_add (xs : List (Bool × Bool)) (c : Bool) (leftTape suffix : List Ssc.Symbol) (p : ℤ) :
    let result := Ssc.addPairs xs c
    let hi := p+2*(xs.length:ℤ)
    let last := Ssc.arithmeticCfg (Ssc.addRead result.2) ((Ssc.pairWord result.1).reverse++leftTape)
      (.sep::suffix) hi
    Ssc.Segment Ssc.addMachine p hi
      (Ssc.arithmeticCfg (Ssc.addRead c) leftTape (Ssc.pairWord xs++ .sep::suffix) p) (3*xs.length) last ∧
    Turing.TM0.step Ssc.addMachine last.1=none ∧
    result.1.map Prod.fst=xs.map Prod.fst ∧
    Ssc.bitsValue (result.1.map Prod.snd) + (if result.2 then 2^xs.length else 0) =
      Ssc.bitsValue (xs.map Prod.fst) + Ssc.bitsValue (xs.map Prod.snd) + (if c then 1 else 0) := by sorry
