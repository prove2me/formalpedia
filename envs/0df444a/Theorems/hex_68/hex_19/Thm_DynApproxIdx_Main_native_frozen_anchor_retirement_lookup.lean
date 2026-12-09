-- Prove2me | Theorems.hex_68.hex_19.Thm_DynApproxIdx_Main_native_frozen_anchor_retirement_lookup
-- name    : DynApproxIdx.Main.native_frozen_anchor_retirement_lookup
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:05:07.084629+00:00
-- url     : https://prove2.me/theorems/6819bdba-2b25-5d9d-b12d-5e7a94a93eae
-- title:
--   Exact native identification of the anchor to retire in three balanced tree descents
-- statement:
--   The linked decremental-directory lookup runs in linear time in the tree height on arbitrary inputs. On a certified frozen anchor directory it returns the exact least living stable ordinal at the requested coordinate, including arbitrarily many inactive IDs at a coincident position.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_44.hex_86.Def_DynApproxIdx_Main_MeasuredAnchorRetirementSearch

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorRetirementSearch DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_frozen_anchor_retirement_lookup (t : Tree) :
    locateCmd.room ∧
    (∀ (R p center : ℕ) (s : NatState),stored R s.mem p t → s.mem 47=p → s.mem 48=center → center<R →
      ∃ k d,BEval R locateCmd s k d ∧ k ≤ 15*height t+20 ∧ sameOutside s d ∧ d.mem 46=codeOf (findId t center)) ∧
    (∀ (σ w p center : ℕ) (s : NatState),stored (cap σ) s.mem p t → s.mem 47=p → s.mem 48=center → center<cap σ →
      8*(locateCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (locateCmd.emit.code pc) → Matches s (view c) →
        ∃ steps,steps ≤ (locateCmd.emit.size+2)*(15*height t+20) ∧ let out:=run P ω c steps
          out.pc=pc+locateCmd.emit.size ∧ (out.mem 46).toNat=codeOf (findId t center) ∧ out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → j≠46 → j≠50 → j≠51 → j≠52 → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ (g : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations g.height g →
      ∀ center,findId (encode gapPayload g) center=(FrozenAnchorDirectory.erase (some g) center).2.1 := by sorry

end DynApproxIdx.Main
