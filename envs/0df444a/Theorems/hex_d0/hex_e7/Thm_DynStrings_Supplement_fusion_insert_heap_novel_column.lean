-- Prove2me | Theorems.hex_d0.hex_e7.Thm_DynStrings_Supplement_fusion_insert_heap_novel_column
-- name    : DynStrings.Supplement.fusion_insert_heap_novel_column
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T07:29:06.113476+00:00
-- url     : https://prove2.me/theorems/d0e7a68b-6bc2-545d-9ccc-c4e97d571074
-- title:
--   Insert a new significant column into a heap fusion node in 962 Word-RAM instructions
-- statement:
--   A 962-instruction Word-RAM routine inserts a fresh key into a nonempty fusion node with room and a newly significant discrepancy bit in its supported range. The machine reads the node and selector metadata from its pointer, repairs the descriptor, opens the column and row, and commits the sorted node with updated positions and free-slot metadata. It preserves space, the allocation frontier, the coin cursor, and the selector header.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_a4.hex_c3.Def_DynStrings_Supplement_FusionHeapInsertNovel

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_insert_heap_novel_column {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr x r s posWidth cap mask width k : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hSelectors : ProjectionSelectorHeader head L.flagsWidth width (k ^ 2 / 2))
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hfresh : x ∉ keys.toFinset) (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·))
    (hcover : Covers keys.toFinset L.positions)
    (hGap : ∀ first, Matches keys.toFinset x first →
      let p := branchBit x first
      L.mask.testBit p = false ∧ p / L.blockWidth < 2 * L.pairs ∧ (bitSupport (L.mask ||| 2 ^ p)).card ≤ k)
    (hSizing : NovelColumnSizing w L r posWidth width k)
    (hRowFit : r * (keys.length + 1) ≤ w) (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hRoom : slots.length < cap) (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) :
    let rank := keyRank keys.toFinset x
    let newKeys := keys.take rank ++ x :: keys.drop rank
    let out := run junk insertHeapNovelColumn ω ⟨0, m, .running⟩ 962
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ newKeys.Pairwise (· < ·) ∧
      ∃ first, Matches keys.toFinset x first ∧ ∃ shift < k ^ 2 / 2,
      ∃ slot next B, slot < cap ∧ slot ∉ slots ∧
        let p := branchBit x first
        let R := (L.reset p shift).addPosition p
        R.Valid w ∧ R.Complete ∧ Covers newKeys.toFinset R.positions ∧
        InsertionHeapNode out.mem addr keyAddr R newKeys (slots.take rank ++ slot :: slots.drop rank)
          r s posWidth cap next B ∧ ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) := by
  sorry
