-- Prove2me | Theorems.hex_83.hex_b3.Thm_DynStrings_Supplement_fusion_node_exact_lookup
-- name    : DynStrings.Supplement.fusion_node_exact_lookup
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T00:01:02.304304+00:00
-- url     : https://prove2.me/theorems/83b302fc-f6f9-5450-94cc-bc0e0b07cf01
-- title:
--   Exact fusion-node lookup in at most 65 Word-RAM instructions
-- statement:
--   Given a prepared fusion node, including a valid projection layout with disjoint shifted supports and a heap block of full keys, a fixed Word-RAM program decides exact membership in 65 instructions. It returns zero when the key is absent, or one plus an index of that key in the full array. It handles empty nodes and preserves the heap, allocation frontier, and random coin cursor.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_9c.hex_4a.Def_DynStrings_Supplement_FusionLookup

open DynStrings.Supplement DynStrings.Supplement.FusionFields

theorem DynStrings.Supplement.fusion_node_exact_lookup {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys : List ℕ) (addr x : ℕ)
    (hV : L.Valid w) (hready : LookupReady m L keys addr x) (hx : x < 2 ^ w)
    (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hrowWidth : L.positions.length + 1 ≤ w)
    (hrowFit : (L.positions.length + 1) * keys.length ≤ w) :
    let f := run junk lookupNode ω ⟨0, m, .running⟩ 65
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  sorry
