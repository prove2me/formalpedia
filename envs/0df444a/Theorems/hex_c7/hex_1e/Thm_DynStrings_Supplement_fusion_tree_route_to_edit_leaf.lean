-- Prove2me | Theorems.hex_c7.hex_1e.Thm_DynStrings_Supplement_fusion_tree_route_to_edit_leaf
-- name    : DynStrings.Supplement.fusion_tree_route_to_edit_leaf
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T13:25:32.208607+00:00
-- url     : https://prove2.me/theorems/c71ef7c2-8661-5497-898b-4c7332d302c0
-- title:
--   Find the writable leaf in a fusion tree
-- statement:
--   Run the balanced fusion-tree lookup on a certified edit path. In at most 179 plus 242 times the height instructions the routine returns the exact leaf descriptor and the saved query. The heap, allocation frontier, and coin cursor are preserved.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_63.hex_75.Def_DynStrings_Supplement_FusionEditPath

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_tree_route_to_edit_leaf {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {m : Mem w} {b x : ℕ} {writes : Finset ℕ} {target bound entry height upper : ℕ}
    {leafRows rows : List (ℕ × Val w)} (path : FusionEditPath m b x writes target bound leafRows entry height upper rows)
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) :
    let out := run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * height)
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 150 = .ptr target ∧ out.mem.regs 151 = .word (BitVec.ofNat w x) := by
  sorry
