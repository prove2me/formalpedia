-- Prove2me | Theorems.hex_b1.hex_54.Thm_DynApproxIdx_Main_contiguous_terminal_copy_indices
-- name    : DynApproxIdx.Main.contiguous_terminal_copy_indices
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:33:47.357228+00:00
-- url     : https://prove2.me/theorems/b1549b23-14f3-510d-a228-a9c8b0c70ef8
-- title:
--   The physical copies of a frozen anchor form exactly one contiguous row interval
-- statement:
--   In an immutable plane, an anchor whose identifier occurs once has exactly the consecutive physical point indices starting at the total size of the preceding anchors. Their number is the product of its left and right terminal counts, including the zero-copy case. Removing its identifier is identical to deleting exactly that interval from the active physical set.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, retirement of the Cartesian products assigned to a frozen anchor.

import Definitions.hex_47.hex_bd.Def_DynApproxIdx_Main_AnchorRowRetirement

namespace DynApproxIdx.Main
open DynApproxIdx.Main.TerminalPairs

theorem contiguous_terminal_copy_indices (before after_:List ℕ) (id:ℕ) (A B:ℕ→List ℕ) (left:id∉before) (right:id∉after_) :
    let plane:=points (before++[id]++after_) A B
    let start:=(points before A B).length
    let len:=(A id).length*(B id).length
    (∀i,(∃p,plane[i]?=some p ∧ p.2.2=id) ↔ i∈Set.Ico start (start+len)) ∧
    copyIndices plane id=(List.range len).map (start+·) ∧
    ∀S:Set ℕ, active plane (S \ {id})=active plane S \ Set.Ico start (start+len) := by sorry
end DynApproxIdx.Main
