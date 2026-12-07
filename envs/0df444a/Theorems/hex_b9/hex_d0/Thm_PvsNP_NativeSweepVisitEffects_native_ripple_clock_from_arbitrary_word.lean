-- Prove2me | Theorems.hex_b9.hex_d0.Thm_PvsNP_NativeSweepVisitEffects_native_ripple_clock_from_arbitrary_word
-- name    : PvsNP.NativeSweepVisitEffects.native_ripple_clock_from_arbitrary_word
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T14:17:33.232045+00:00
-- url     : https://prove2.me/theorems/b9d0512b-b8f0-51bc-a2ea-ead2c1fbacae
-- title:
--   Exact native ripple-counter output clock from an arbitrary marked starting word
-- statement:
--   Start the fixed native one-work-tape ripple counter at the left marker of an arbitrary k-bit least-significant-first word with value v. The rest of the tape and prior output are arbitrary. Prove the counter is live and keeps its original output through 2(k+1)(2^k-v) ticks. It appends its prescribed symbol and halts at the next tick and remains halted thereafter. Width zero is included.
-- source:
--   Exact output clock of the fixed native ripple sweep (Prove2Me ccbdf774-1ab5-5543-a452-7652505d4047), exact numeric decoding at each round, and iteration from a checkpoint.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.NativeSweepVisitEffects.native_ripple_clock_from_arbitrary_word (input : List ℕ) (out time : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    let row := fun (state : ℕ) (readSymbol : Option ℕ) (writeSymbol : Option (Option ℕ))
      (movement : SignType) (next output : Option ℕ) =>
      ((⟨state, none, [readSymbol]⟩, ⟨.zero, [(writeSymbol, movement)], output, next⟩) : Key × Act)
    let machine : Desc := ⟨1, 3, [
      row 3 (some 2) none .pos (some 2) none,
      row 4 (some 2) none .zero none (some out),
      row 1 (some 0) none .pos (some 1) none,
      row 1 (some 1) none .pos (some 1) none,
      row 2 (some 0) (some (some 1)) .pos (some 1) none,
      row 2 (some 1) (some (some 0)) .pos (some 2) none,
      row 1 (some 3) none .neg (some 3) none,
      row 2 (some 3) none .neg (some 4) none,
      row 3 (some 0) none .neg (some 3) none,
      row 3 (some 1) none .neg (some 3) none,
      row 4 (some 0) none .neg (some 4) none,
      row 4 (some 1) none .neg (some 4) none]⟩
    let initial : SCfg := ⟨some 3, 0,
      [⟨z, left, some 2 :: bits.map (fun b => some (if b then 1 else 0)) ++ some 3 :: right⟩]⟩
    let value := bits.foldr (fun b rest => b.toNat + 2*rest) 0
    let clock := 2*(bits.length+1)*(2^bits.length-value)
    let c := (stepOut machine input)^[time] (initial, emitted)
    (c.2, c.1.state.isNone) =
      if time ≤ clock then (emitted, false) else (emitted ++ [out], true) := by
  sorry
