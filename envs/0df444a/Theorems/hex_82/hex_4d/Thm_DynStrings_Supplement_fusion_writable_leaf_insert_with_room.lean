-- Prove2me | Theorems.hex_82.hex_4d.Thm_DynStrings_Supplement_fusion_writable_leaf_insert_with_room
-- name    : DynStrings.Supplement.fusion_writable_leaf_insert_with_room
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T14:50:06.506411+00:00
-- url     : https://prove2.me/theorems/824d94d8-9c07-5097-b17d-d56eacbba9f8
-- title:
--   Insert into a writable fusion leaf with a spare slot
-- statement:
--   The heap program starts with a writable fusion leaf, a fresh key, and a payload. It inserts the pair at the correct rank in 982 instructions. It preserves space, all other heap blocks, and the writable certificate with the same addresses.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_51.hex_2f.Def_DynStrings_Supplement_FusionOwnedInsertion

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_writable_leaf_insert_with_room {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (entry upper x : ℕ) (blocks : FusionLeafBlocks) (rows : List (ℕ × Val w)) (value : Val w)
    (h : WritableFusionLeaf m entry blocks upper rows)
    (hw : 5 ≤ w) (hFits : x ≤ upper) (hFresh : x ∉ (rows.map Prod.fst).toFinset) (hRoom : rows.length < h.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 151 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionLeaf ω ⟨0, m, .running⟩ 982
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame blocks.writes m out.mem ∧
      Nonempty (WritableFusionLeaf out.mem entry blocks upper (rows.take (keyRank (rows.map Prod.fst).toFinset x) ++ (x, value) ::
        rows.drop (keyRank (rows.map Prod.fst).toFinset x))) := by
  sorry
