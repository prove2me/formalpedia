-- Prove2me | Theorems.hex_49.hex_6b.Thm_DynApproxIdx_Main_frozen_anchor_rectangle_records
-- name    : DynApproxIdx.Main.frozen_anchor_rectangle_records
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:42:54.196658+00:00
-- url     : https://prove2.me/theorems/496b0ebc-5404-5f96-99ed-481205786b73
-- title:
--   The actual block-local Hamming and edit rectangles return exactly the hard-query trace records
-- statement:
--   For all split slots and all four query types, the union of the independently frozen dictionary rectangle answers after stable-ID lookup is exactly the global parse-aware record set, with one logarithmic read per returned identifier.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_05.hex_fd.Def_DynApproxIdx_Main_FrozenAnchorRectangleQuery

namespace DynApproxIdx.Main

open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.LocatedAnchorCatalog DynApproxIdx.Main.FrozenAnchorRectangleQuery DynApproxIdx.Main.AnchorRect

theorem frozen_anchor_rectangle_records (κ : QKind) (k v : ℕ) (P : List ℕ) (p t : List ParseSymbol) (alpha reach : ℕ)
    (tree : RowSeq) (ok : Sound IndexedAnchorRows.operations tree) (source : flatten tree=(parseRuns t).map packed)
    (texts : ℕ→List ℕ) (bs : List Block) (well : ∀ b∈bs,Ready b)
    (state : (pool texts bs).Perm (snapshot tree (fragmentSpelling t) alpha reach)) :
    results κ k v P p alpha texts bs=(records κ k v P p t alpha reach : Set SplitRecord) ∧
    ∀ b∈bs,∀ slot (id : ℕ),id∈search κ k P (splitAtSlot p alpha slot) texts b →
      (FrozenAnchorCoordinates.read b.positions id).1.2=true ∧
      (FrozenAnchorCoordinates.read b.positions id).2≤Nat.clog 2 (b.table.size+1)+1 := by sorry

end DynApproxIdx.Main
