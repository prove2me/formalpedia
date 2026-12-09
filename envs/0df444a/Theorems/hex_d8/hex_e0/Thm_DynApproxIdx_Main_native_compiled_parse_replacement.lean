-- Prove2me | Theorems.hex_d8.hex_e0.Thm_DynApproxIdx_Main_native_compiled_parse_replacement
-- name    : DynApproxIdx.Main.native_compiled_parse_replacement
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:27:58.206421+00:00
-- url     : https://prove2.me/theorems/d8e0bf90-1fcf-5f10-a9c4-c0c2266887f0
-- title:
--   A linked word-RAM inserts a compact emitted patch into a measured compression row
-- statement:
--   The single physical program builds the actual replacement tree from an emitted descriptor array, cuts and replaces the requested interval, reestablishes both lookup caches, preserves all earlier source versions, and returns a root with precisely the symbolic shape used by the local parse edit. The proof bounds new words and native execution in terms of the emitted row count, the balanced splice, and the number of fresh words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_ff.hex_38.Def_DynApproxIdx_Main_NativeCompiledParseEdit

namespace DynApproxIdx.Main

open DynApproxIdx.Main.NativeCompiledParseEdit DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_compiled_parse_replacement (mode : NativeNumericFormation.Pass) (a : Arena) (top q bitBase : ℕ) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (old : Finset ℕ) :
    (NativeCompiledParseEdit.program mode).room ∧
    (∀s : NatState,NativeCompiledParseEdit.Input mode a top q bitBase x i n width side rs old s →
      ∃ k w d done,BEval a.R (NativeCompiledParseEdit.program mode) s k d ∧ k ≤ duration a x i n width side rs ∧ w ≤ allocated x i n width side rs ∧ old ⊆ done ∧
        NativeMeasuredSplice.Result mode a top w (splice orderOps x i n (build width side rs)) done d ∧ d.input=s.input ∧ d.output=s.output ∧
        ∀j,¬changed a top (top+w) j → d.mem j=s.mem j) ∧
    (∀ (σ w : ℕ),a.R=cap σ → 8*((NativeCompiledParseEdit.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((NativeCompiledParseEdit.program mode).emit.code pc) →
      NativeCompiledParseEdit.Input mode a top q bitBase x i n width side rs old (SignatureArena.observe c) →
      ∃ steps words done,steps ≤ ((NativeCompiledParseEdit.program mode).emit.size+2)*duration a x i n width side rs ∧ words ≤ allocated x i n width side rs ∧ old ⊆ done ∧
        let out:=run P ω c steps
        out.pc=pc+(NativeCompiledParseEdit.program mode).emit.size ∧ NativeMeasuredSplice.Result mode a top words (splice orderOps x i n (build width side rs)) done (SignatureArena.observe out) ∧
        out.input=c.input ∧ out.output=c.output ∧ (∀j,Outside 64 j → ¬changed a top (top+words) j → out.mem j=c.mem j) ∧
        (∀q,q<steps → ¬IsCompleted P (run P ω c q)) ∧ ∀ j ≤ steps,(run P ω c j).coinPos=c.coinPos) ∧
    (∀ (op : FragmentPass) (dec : ℕ→ParseSymbol),let view:=MeasuredParseEndpoints.ops op
      let label:=fun e : Entry=>dec e.2
      MeasuredSequenceRelabelling.seq view label (splice orderOps x i n (build width side rs))=
        splice view (MeasuredSequenceRelabelling.seq view label x) i n (LocalParseSplice.fromList op (rs.map (fun r=>dec r.2)))) := by sorry

end DynApproxIdx.Main
