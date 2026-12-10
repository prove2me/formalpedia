-- Prove2me | Theorems.hex_c4.hex_62.Thm_DynApproxIdx_Main_native_fixed_scale_dual_fringe_buffers
-- name    : DynApproxIdx.Main.native_fixed_scale_dual_fringe_buffers
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T10:34:52.160575+00:00
-- url     : https://prove2.me/theorems/c4621f7b-4758-5bd1-b4f1-48ffb4a8a0c2
-- title:
--   A fixed-scale edit builds both physical fringe buffers from its current parse row
-- statement:
--   Consider the pass row of a signature parse, a cut, and two disjoint buffers containing the removed and inserted identifier sequences. A single word-RAM routine reads both unchanged contexts of that row, selects the optional boundary identifiers and their run multiplicities, and extends both buffers with the exact three-word records required for the next parse pass. The work is at most 96(h+1)+82 bounded commands, where h is the stored tree height, independently of the middle lengths and of the external run multiplicities. Memory outside the specified bands, span headers and context scratch is preserved. The linked binary runs within a fixed constant factor, consuming no coin words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 7, local reparsing of a substitution, insertion or removal.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.RangeTree.RAM

theorem native_fixed_scale_dual_fringe_buffers (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table) (done : Finset ℕ)
    (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn : ℕ) (before after : List ℕ) (width : ℕ→ℕ) (side : ℕ→Bool) :
    let cmd:=DualPatchFringes.program (NativeParseInfo.kind op)
    let T:=96*(levels (form x)+1)+82
    cmd.room ∧ (∀ s : NatState,DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after width side s →
      ∃ (k : ℕ) (d : NatState),k ≤ T ∧ BEval a.R cmd s k d ∧ DualPatchFringes.Output op U i bo bn x dec name before after width side s d) ∧
    ∀ (σ w : ℕ),a.R=cap σ → 8*(cmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (cmd.emit.code pc) →
      DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after width side (FixedScaleController.observe c) →
      ∃ k,k ≤ (cmd.emit.size+2)*T ∧ let d:=run P ω c k
        d.pc=pc+cmd.emit.size ∧ DualPatchFringes.Output op U i bo bn x dec name before after width side (FixedScaleController.observe c) (FixedScaleController.observe d) ∧
        (∀ l<k,¬IsCompleted P (run P ω c l)) ∧ ∀ l ≤ k,(run P ω c l).coinPos=c.coinPos ∧ usedCells (run P ω c l) ≤ usedCells c+l := by sorry
end DynApproxIdx.Main
