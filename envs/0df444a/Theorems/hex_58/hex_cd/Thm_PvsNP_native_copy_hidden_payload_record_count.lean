-- Prove2me | Theorems.hex_58.hex_cd.Thm_PvsNP_native_copy_hidden_payload_record_count
-- name    : PvsNP.native_copy_hidden_payload_record_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:07:24.179047+00:00
-- url     : https://prove2.me/theorems/58cd767a-1f94-5363-a198-7204a619d3ab
-- title:
--   A coarse native copy phase has one fine destination per Boolean word
-- statement:
--   A fixed native machine copies a Boolean work word onto a blank second work tape and silently moves both heads to the right. After identifying the two nonblank values, every word of the same length produces identical projected native configurations at every step through the end of copying. If a side record recovers the exact final destination left list, its type has at least two to the input width many values.
-- source:
--   Exact two-row native copy phase and finite-fiber counting.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

theorem PvsNP.native_copy_hidden_payload_record_count {Record : Type} [Fintype Record] (n : ℕ) (encode : (Fin n → Bool) → Record)
    (decode : Record → List (Option ℕ)) :
    let symbol := fun b : Bool => if b then some (1 : ℕ) else some 0
    let action := fun b : Bool =>
      (⟨.zero, [(none, .pos), (some (symbol b), .pos)], none, some 0⟩ :
        Turing.MultiTapeTM.Universal.Act)
    let d : Turing.MultiTapeTM.Universal.Desc := ⟨2, 0, [
      (⟨0, none, [some 0, none]⟩, action false),
      (⟨0, none, [some 1, none]⟩, action true)]⟩
    let start := fun bits : List Bool =>
      (⟨some 0, 1, [⟨0, [], bits.map symbol⟩, ⟨0, [], []⟩]⟩ :
        Turing.MultiTapeTM.Universal.SCfg)
    let run := fun (time : ℕ) (bits : List Bool) =>
      (fun c => (Turing.MultiTapeTM.Universal.stepWith d c none).1)^[time] (start bits)
    let coarse := fun c : Turing.MultiTapeTM.Universal.SCfg =>
      (⟨c.state, c.inputPos, c.workTapes.map (fun t =>
        ⟨t.head, t.left.map (Option.map (fun _ => 0)), t.right.map (Option.map (fun _ => 0))⟩)⟩ :
          Turing.MultiTapeTM.Universal.SCfg)
    (∀ (x y : Fin n → Bool) t, t ≤ n →
      coarse (run t (List.ofFn x)) = coarse (run t (List.ofFn y))) ∧
    ((∀ x, decode (encode x) = ((run n (List.ofFn x)).workTapes[1]?).elim []
        Turing.MultiTapeTM.Universal.Tape.left) → 2 ^ n ≤ Fintype.card Record) := by sorry
