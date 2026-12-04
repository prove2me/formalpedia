-- Prove2me | Theorems.hex_4d.hex_07.Thm_DynStrings_Supplement_fusion_insert_new_column_and_rows
-- name    : DynStrings.Supplement.fusion_insert_new_column_and_rows
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T01:12:41.501963+00:00
-- url     : https://prove2.me/theorems/4d073f88-4ad8-5e83-93ff-65ec07fcf1f1
-- title:
--   Insert a fusion-node column and key in 105 Word-RAM instructions
-- statement:
--   Starting with the old column order and the stated register and capacity conditions, a 105-instruction Word-RAM routine produces the exact compressed-trie care and branch matrices after key insertion. It preserves the heap, allocator and coin cursor.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_bb.hex_af.Def_DynStrings_Supplement_FusionMatrixInsert

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_insert_new_column_and_rows {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} {query first : ℕ} (ha : Matches keys query first) (hx : query ∉ keys)
    (lo hi earlier later : List ℕ) (r i : ℕ)
    (hiw : i < (lo ++ hi).length) (hfirst : (lo ++ hi)[i] = first)
    (hc : Covers keys (earlier ++ later)) (hk : ∀ k ∈ lo ++ hi, k ∈ keys)
    (hp : branchBit query first ∉ earlier ++ later)
    (hsort : (earlier ++ branchBit query first :: later).Pairwise (· < ·))
    (hwidth : (earlier ++ branchBit query first :: later).length < r)
    (hfit : r * (lo ++ query :: hi).length ≤ w)
    (hready : RowInsertionReady m (makeRowInsertionArgs keys (lo ++ hi) (earlier ++ later)
      (earlier ++ branchBit query first :: later) query first r earlier.length i (r * lo.length)))
    (hret : m.regs 33 ≠ .word 0) :
    let W := BitVec.ofNat w
    let cols := earlier ++ branchBit query first :: later
    let out := run junk insertFusionRowsNewColumn ω ⟨0, m, .running⟩ 105
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W (pack r ((lo ++ query :: hi).map
        (fun k => project cols (rowCare (insert query keys) k))))) ∧
      out.mem.regs 1 = .word (W (pack r ((lo ++ query :: hi).map
        (fun k => project cols (rowBranch (insert query keys) k))))) := by
  sorry
