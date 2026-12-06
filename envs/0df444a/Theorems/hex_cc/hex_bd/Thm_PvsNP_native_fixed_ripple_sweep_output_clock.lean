-- Prove2me | Theorems.hex_cc.hex_bd.Thm_PvsNP_native_fixed_ripple_sweep_output_clock
-- name    : PvsNP.native_fixed_ripple_sweep_output_clock
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:22:27.304344+00:00
-- url     : https://prove2.me/theorems/ccbdf774-1ab5-5543-a452-7652505d4047
-- title:
--   The exact clock of a fixed native ripple counter
-- statement:
--   Start the displayed twelve-row single-work-tape machine at the left sentinel of k zero bits followed by its right sentinel. The original output is preserved and the machine stays live through time 2(k+1)2^k. One step later the requested symbol is first appended and the machine halts. This conclusion holds at every observation time and leaves arbitrary surrounding tape cells available.
-- source:
--   Native multitape Turing machine trace verification

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.native_fixed_ripple_sweep_output_clock (input : List ℕ) (out k time : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) :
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
      [⟨z, left, some 2 :: List.replicate k (some 0) ++ some 3 :: right⟩]⟩
    let clock := 2 * (k + 1) * 2^k
    let c := (stepOut machine input)^[time] (initial, emitted)
    (c.2, c.1.state.isNone) =
      if time ≤ clock then (emitted, false) else (emitted ++ [out], true) := by sorry
