-- Prove2me | Theorems.hex_c8.hex_46.Thm_DynStrings_Supplement_fusion_patch_existing_rows
-- name    : DynStrings.Supplement.fusion_patch_existing_rows
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T00:53:10.646629+00:00
-- url     : https://prove2.me/theorems/c8467f9a-14b6-517e-b12f-10ffe39d6b76
-- title:
--   Patch all old fusion-node rows in 20 Word-RAM instructions
-- statement:
--   From the prepared fixed-width old matrices in final column order, a Word-RAM program returns in 20 instructions with the exact updated care and branch matrices for the existing keys after inserting the query. It preserves the heap, allocator and coin cursor.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_b7.hex_57.Def_DynStrings_Supplement_FusionRowPatch

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_patch_existing_rows {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} {query first : ℕ} (ha : Matches keys query first) (hx : query ∉ keys)
    (rows columns : List ℕ) (r col : ℕ) (hc : Covers keys columns)
    (hk : ∀ k ∈ rows, k ∈ keys) (hwidth : columns.length < r) (hcol : col < r)
    (hrw : r ≤ w) (hfit : r * rows.length ≤ w)
    (hindex : ∀ i, columns[i]? = some (branchBit query first) ↔ i = col)
    (hsort : columns.Pairwise (· < ·)) :
    let W := BitVec.ofNat w
    let p := branchBit query first
    let q := project columns first.testBit
    let b := rows.map (fun k => project columns (rowBranch keys k))
    let c := rows.map (fun k => project columns (rowCare keys k))
    let saved := m.putWords 10 [pack r c, if first.testBit p then 1 else 0, 1]
    let start := saved.putWords 0 [q, pack r b, pack r c, ones r rows.length,
      guards r rows.length, col + 1, 0, r - 1 - col]
    let out := run junk patchExistingRows ω ⟨0, start, .running⟩ 20
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 2 = .word (W (pack r (rows.map (fun k => project columns (rowCare (insert query keys) k))))) ∧
      out.mem.regs 1 = .word (W (pack r (rows.map (fun k => project columns (rowBranch (insert query keys) k))))) := by
  sorry
