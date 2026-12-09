-- Prove2me | Theorems.hex_99.hex_a6.Thm_DynApproxIdx_Main_repack_frozen_anchor_blocks
-- name    : DynApproxIdx.Main.repack_frozen_anchor_blocks
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:44:54.916856+00:00
-- url     : https://prove2.me/theorems/99a64164-bf15-5388-9b4c-38d4c4ffbcf3
-- title:
--   Compaction of frozen rectangle dictionaries and commutation with edit catch-up
-- statement:
--   All and only live stable references enter the repacked dictionary, preserving multiplicities. Replaying a later concrete anchor deletion and translation on the repacked block has the same result as replaying it on all its sources, even with inactive coincident coordinates. Preparation has an explicit quasilinear work bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_52.hex_fe.Def_DynApproxIdx_Main_FrozenAnchorCompaction

namespace DynApproxIdx.Main

open DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.FrozenAnchorCompaction

theorem repack_frozen_anchor_blocks (bs : List Block) (ok : ∀ b∈bs, Ready b) :
    let fused:=repack bs
    let N:=FrozenAnchorCompaction.mass bs
    Ready fused.1 ∧ fused.1.table.toList=(gather bs).1.map Prod.snd ∧
    (gather bs).1.Perm (bs.flatMap (fun b=>(scan b).1)) ∧ fused.1.table.size≤N ∧
    fused.2≤N*(2*Nat.clog 2 (N+1)+bs.length+5) ∧
    ∀ texts : ℕ→List ℕ, (view texts fused.1).Perm (pool texts bs) ∧
      ∀ (lost : List ℕ) (edits : List (Bool×ℕ)), ((pool texts bs).map Prod.fst).Nodup →
        (view texts (advance fused.1 lost edits).block).Perm
          (pool texts (bs.map (fun b=>(advance b lost edits).block))) := by sorry

end DynApproxIdx.Main
