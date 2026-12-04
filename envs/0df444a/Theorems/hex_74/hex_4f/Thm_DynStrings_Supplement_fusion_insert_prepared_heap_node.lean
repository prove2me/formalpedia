-- Prove2me | Theorems.hex_74.hex_4f.Thm_DynStrings_Supplement_fusion_insert_prepared_heap_node
-- name    : DynStrings.Supplement.fusion_insert_prepared_heap_node
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T02:32:26.663395+00:00
-- url     : https://prove2.me/theorems/744f4353-d5eb-5458-970d-bac1c4855d8c
-- title:
--   Insert a key and commit the prepared fusion-node layout in 200 Word-RAM instructions
-- statement:
--   The program executes at most 200 Word-RAM instructions. From a prepared descriptor and spare slot it inserts a key with a new significant column, then produces the exact mutable heap-node representation read by the lookup and rank routines. It preserves total allocated space, the allocation frontier, and the coin cursor.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_9e.hex_db.Def_DynStrings_Supplement_FusionPreparedInsert

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_insert_prepared_heap_node {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (lk hk ls hs earlier later : List ℕ)
    (addr keyAddr query slot r s first i : ℕ)
    (h : PreparedNodeInsert m L lk hk ls hs addr keyAddr query slot r s)
    (hmatch : Matches (lk ++ hk).toFinset query first) (hquery : query ∉ (lk ++ hk).toFinset)
    (hi : i < (lk ++ hk).length) (hfirst : (lk ++ hk)[i] = first)
    (hcover : Covers (lk ++ hk).toFinset (earlier ++ later))
    (hcolumns : L.positions = earlier ++ branchBit query first :: later)
    (hpivot : branchBit query first ∉ earlier ++ later)
    (hsort : L.positions.Pairwise (· < ·)) (hwidth : L.positions.length < r)
    (hrow : RowInsertionReady m (makeRowInsertionArgs (lk ++ hk).toFinset (lk ++ hk)
      (earlier ++ later) L.positions query first r earlier.length i (r * lk.length)))
    (hr : m.regs 33 ≠ .word 0) :
    let out := run junk insertPreparedNodeNewColumn ω ⟨0, m, .running⟩ 200
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      ∃ head, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head := by
  sorry
