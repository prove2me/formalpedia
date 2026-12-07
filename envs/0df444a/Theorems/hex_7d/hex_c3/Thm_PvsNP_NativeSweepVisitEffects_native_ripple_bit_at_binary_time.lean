-- Prove2me | Theorems.hex_7d.hex_c3.Thm_PvsNP_NativeSweepVisitEffects_native_ripple_bit_at_binary_time
-- name    : PvsNP.NativeSweepVisitEffects.native_ripple_bit_at_binary_time
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T14:19:40.945042+00:00
-- url     : https://prove2.me/theorems/7dc30e2c-83ff-510c-8e03-41d1e2356db0
-- title:
--   Exact addressed data bit of the native ripple counter at binary time
-- statement:
--   Start the fixed native ripple counter at the left marker of an arbitrary little-endian counter word of width k and value v. Its two tape tails and prior output may be arbitrary. Let R=2(k+1), q=v+floor(t/R), and p=t mod R. For t preceding the overflow dock and 0≤j<k, the data bit at address j is bit j of q+[j+2≤p], even during a partial forward scan or rewind. Prove the formula for the actual native configuration.
-- source:
--   Exact native fixed ripple-sweep clock (ccbdf774-1ab5-5543-a452-7652505d4047) extended to partial rounds and individual addressed cells.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.NativeSweepVisitEffects.native_ripple_bit_at_binary_time (input : List ℕ) (out time j : ℕ) (z : ℤ)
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
    let stride := 2*(bits.length+1)
    let cfg := ((stepOut machine input)^[time] (initial, emitted)).1
    let tape := cfg.workTapes.headD default
    j < bits.length → time < stride*(2^bits.length-value) →
      (tape.left.reverse ++ tape.right)[left.length+1+j]? =
        some (some (if (time/stride+value+(if j+2 ≤ time%stride then 1 else 0)).testBit j then 1 else 0)) := by
  sorry
