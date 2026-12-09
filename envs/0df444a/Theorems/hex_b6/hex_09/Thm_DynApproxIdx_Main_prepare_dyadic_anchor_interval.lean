-- Prove2me | Theorems.hex_b6.hex_09.Thm_DynApproxIdx_Main_prepare_dyadic_anchor_interval
-- name    : DynApproxIdx.Main.prepare_dyadic_anchor_interval
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:47:10.74387+00:00
-- url     : https://prove2.me/theorems/b609d30c-cfeb-5aa3-aa95-e21b98932bad
-- title:
--   Quasilinear preparation of exact dyadic anchor snapshots from currently live dictionary blocks
-- statement:
--   The selected source pieces cover exactly the designated birth interval with a logarithmic number of blocks and bounded total frozen slots. The actual compacted dictionary has exactly the live anchor keys contributed by those births, and incurs the stated work bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_f4.hex_74.Def_DynApproxIdx_Main_DyadicAnchorPreparation

namespace DynApproxIdx.Main

open DynApproxIdx.Main.DyadicAnchorPreparation DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.LocatedAnchorCatalog

theorem prepare_dyadic_anchor_interval (h j per : ℕ) (source : Piece→Block) (texts : ℕ→List ℕ) (batch : ℕ→List Located)
    (r : ∀ p∈cover ((j+1)*2^h), Ready (source p) ∧ (source p).table.size ≤ per*size p ∧
      (view texts (source p)).Perm ((births p).flatMap batch)) :
    let n:=(j+1)*2^h
    let src:=window h j
    let built:=build source h j
    let cap:=per*2^h
    src.flatMap births=List.range' (j*2^h) (2^h) ∧
    src.length ≤ 3*(Nat.log 2 n+1)+2 ∧
    FrozenAnchorCompaction.mass (src.map source) ≤ cap ∧
    Ready built.1 ∧ built.1.table.size ≤ cap ∧
    (view texts built.1).Perm ((List.range' (j*2^h) (2^h)).flatMap batch) ∧
    built.2 ≤ cap*(2*Nat.clog 2 (cap+1)+3*(Nat.log 2 n+1)+7) := by sorry

end DynApproxIdx.Main
