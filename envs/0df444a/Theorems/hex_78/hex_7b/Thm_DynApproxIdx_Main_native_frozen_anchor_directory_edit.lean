-- Prove2me | Theorems.hex_78.hex_7b.Thm_DynApproxIdx_Main_native_frozen_anchor_directory_edit
-- name    : DynApproxIdx.Main.native_frozen_anchor_directory_edit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:17:17.030097+00:00
-- url     : https://prove2.me/theorems/787ba6bd-2b7d-5b70-9c22-438ea09fb080
-- title:
--   Complete native frozen-anchor erasure and suffix motion
-- statement:
--   The linked native program handles empty and nonempty directories, finds and returns the exact retired ID, updates precisely the crossing gap for a text edit and shares every older tree. Its time and fresh space are logarithmic in the block size.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_5d.hex_8b.Def_DynApproxIdx_Main_NativeFrozenDirectoryEdit

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorArena DynApproxIdx.Main.MeasuredAnchorRetirementSearch DynApproxIdx.Main.NativeFrozenDirectoryEdit DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_frozen_anchor_directory_edit (e : Edit) :
    (editCmd e).room ∧
    (∀ (R : ℕ) (s : NatState),0<R → s.mem 47=0 → BEval R (editCmd e) s 2 (s.put 46 0)) ∧
    (∀ (R top p center : ℕ) (s : NatState) (t : Tree),placed R top s.mem p t → s.mem 6=top → s.mem 47=p → s.mem 48=center →
      center<R → top+9*(height t+1)<R → weight .letters t+1<R → Ran e (editCmd e) R top p center s t) ∧
    (∀ (σ w top p center : ℕ) (s : NatState) (t : Tree),placed (cap σ) top s.mem p t → s.mem 6=top → s.mem 47=p → s.mem 48=center →
      center<cap σ → top+9*(height t+1)<cap σ → weight .letters t+1<cap σ →
      8*((editCmd e).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((editCmd e).emit.code pc) → Matches s (view c) →
        let finish:=top+freshWords e center t
        ∃ steps,steps ≤ ((editCmd e).emit.size+2)*(36*(height t+2)) ∧ let out:=run P ω c steps
          out.pc=pc+(editCmd e).emit.size ∧ (out.mem 6).toNat=finish ∧ (out.mem 47).toNat=(if (plan e t center).isSome then top else p) ∧
          (out.mem 46).toNat=answer e center t ∧ placed (cap σ) finish (fun j=>(out.mem j).toNat) (out.mem 47).toNat (edited e center t) ∧
          out.input=c.input ∧ out.output=c.output ∧ (∀ j,Outside 64 j → ordinary j → (j<top ∨ finish ≤ j) → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ (g : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations g.height g → ∀ p,
      (∀ ins,edited (.shift ins) p (encode gapPayload g)=encode gapPayload (FrozenAnchorCoordinates.shiftTree ins p g).1) ∧
      some (edited .retire p (encode gapPayload g))=(FrozenAnchorDirectory.erase (some g) p).1.map (encode gapPayload) ∧
      answer .retire p (encode gapPayload g)=codeOf (FrozenAnchorDirectory.erase (some g) p).2.1 := by sorry

end DynApproxIdx.Main
