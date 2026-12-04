-- Prove2me | Theorems.hex_bb.hex_7c.Thm_DynStrings_Supplement_fusion_heap_queries
-- name    : DynStrings.Supplement.fusion_heap_queries
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T00:11:49.374821+00:00
-- url     : https://prove2.me/theorems/bb7c79f4-e789-5e68-9f6a-2dbfc1c6522c
-- title:
--   Heap-backed exact lookup and strict rank in a fusion node
-- statement:
--   From the query word and node pointer, exact lookup runs in at most 125 instructions and returns zero when the key is absent, or one plus a matching row index. For a nonempty node in strict sorted order, strict rank runs in at most 186 instructions and returns the number of stored keys below the query. The statements assume the stated valid heap representation and preserve the heap, allocation frontier and coin cursor.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_b2.hex_f2.Def_DynStrings_Supplement_FusionHeapQueries

open DynStrings.Supplement DynStrings.Supplement.FusionFields

theorem DynStrings.Supplement.fusion_heap_queries {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys : List ℕ) (addr keyAddr x : ℕ) (head : Block w)
    (hword : 5 ≤ w) (hx : x < 2 ^ w) (hV : L.Valid w)
    (hnode : HeapNode m addr keyAddr L keys head)
    (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hrowWidth : L.positions.length + 1 ≤ w)
    (hrowFit : (L.positions.length + 1) * keys.length ≤ w) :
    (let f := run junk lookupHeapNode ω ⟨0, m, .running⟩ 125
     f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
       f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin) ∧
    (keys ≠ [] → keys.Pairwise (· < ·) →
     let f := run junk rankHeapNode ω ⟨0, m, .running⟩ 186
     f.status = .halted ∧ f.mem.regs 0 = .word
       (BitVec.ofNat w (FusionTrie.keyRank keys.toFinset x)) ∧
       f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin) := by
  sorry
