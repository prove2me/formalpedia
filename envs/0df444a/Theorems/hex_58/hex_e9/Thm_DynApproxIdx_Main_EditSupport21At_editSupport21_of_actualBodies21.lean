-- Prove2me | Theorems.hex_58.hex_e9.Thm_DynApproxIdx_Main_EditSupport21At_editSupport21_of_actualBodies21
-- name    : DynApproxIdx.Main.EditSupport21At.editSupport21_of_actualBodies21
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-16T15:34:14.453096+00:00
-- url     : https://prove2.me/theorems/58e92987-c426-5dd8-b981-52cc1536d517
-- title:
--   Edit half of Theorem 1.1 at the repaired E21 certificate (exponent four, $K=\max(C_0,10^{24})$)
-- statement:
--   At clock exponent four and counting constant $K=\max(C_0,10^{24})$, the repaired E21 actual-body certificate of the fixed-scale word-RAM machine — the first-edit branch at the arena-pinned image without the false `Live` conjunct, the non-empty branch, the per-patch published certificates and body equalities, and the folded directory reserve — yields the installed edit run contract: for every restricted workload and every admissible word size, each insertion and deletion is completed by the committed update program with the recorded result inside the stated cell and step budgets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; certificate shape from the machine-checked audits of waves 21-28 (the E19 empty-history Live conjunct is false at the one-operation probe).

import Definitions.hex_57.hex_9d.Def_DynApproxIdx_Main_ActualBodies19
import Definitions.hex_de.hex_de.Def_DynApproxIdx_Main_D02Assembly20At
import Definitions.hex_cb.hex_e2.Def_DynApproxIdx_Main_ActualBodies21
import Definitions.hex_01.hex_55.Def_DynApproxIdx_Main_D02Assembly21At

namespace DynApproxIdx.Main.EditSupport21At

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleController (header arenaSize levels)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.Wave9RouteA (editOfOp)
open DynApproxIdx.Main.RangeTree.RAM (cap NatState)
open DynApproxIdx.Main.OrderedNameTable MeasuredSequence SignatureArena
open DynApproxIdx.Main.Wave12Counting
open DynApproxIdx.Main.Wave12Edit
open DynApproxIdx.Main.Wave14Counting
open DynApproxIdx.Main.Wave16Edit
open DynApproxIdx.Main.Wave17Edit
open DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.Wave24Edit
open DynApproxIdx.Main.Wave25Pin
open DynApproxIdx.Main.Wave28Repair

/-- The E21 edit port: the repaired actual-body certificate at the pinned E20 image gives
the installed edit contract at `c = 2`, `e = 4`, `levels = 0`, `power = 1`, `K = countingK18 C₀`. -/
theorem editSupport21_of_actualBodies21 {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt21 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (pinnedFinalUniformImage20 w k s σ ops) := by sorry

end DynApproxIdx.Main.EditSupport21At
