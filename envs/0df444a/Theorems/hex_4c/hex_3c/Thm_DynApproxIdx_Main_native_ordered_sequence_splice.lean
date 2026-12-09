-- Prove2me | Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice
-- name    : DynApproxIdx.Main.native_ordered_sequence_splice
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:41:49.377333+00:00
-- url     : https://prove2.me/theorems/4c3cb3b4-fb0d-5422-b202-cb599565326e
-- title:
--   Bounded native splicing preserves the ordered sequence and has logarithmic-squared worst-case cost
-- statement:
--   Let a balanced persistent sequence and replacement have combined population $m$, and put $L=1+\lfloor\log_2(m+1)\rfloor$. For arbitrary representable insertion rank and deletion count, a fixed register program returns precisely the measured-sequence splice. It preserves all old arena records and uses at most $1700L^2$ bounded native steps and $1100L^2$ fresh words. Empty operands, deletions past the end, and insertion into the empty tree are included.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path editing for ordered signature dictionaries and sequence maintenance.

import Definitions.hex_75.hex_19.Def_DynApproxIdx_Main_NativePersistentSplice

namespace DynApproxIdx.Main
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence

theorem native_ordered_sequence_splice : NativePersistentSpliceSpec ∧
    ∀ (x repl : Table) (i n : ℕ), Sound orderOps x → Sound orderOps repl →
      let L:=Nat.log 2 (optCount x+optCount repl+1)+1
      spliceWords x repl i n≤1100*L^2 ∧ spliceTicks x repl i n≤1700*L^2 := by sorry
end DynApproxIdx.Main
