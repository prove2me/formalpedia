-- Prove2me | Theorems.hex_87.hex_c2.Thm_DynApproxIdx_Main_clipped_fragment_edge_anchors
-- name    : DynApproxIdx.Main.clipped_fragment_edge_anchors
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:23:47.724527+00:00
-- url     : https://prove2.me/theorems/87c21f9c-883d-5da9-b2da-efa29bfecfb7
-- title:
--   Only boundedly many edge anchors change when a text fragment is parsed separately
-- statement:
--   Parsing a fragment separately under the same passes can create locally eligible anchors. Every such anchor is in at most (2(h+r+1))·(2(a+1)) directly enumerable edge-row positions, or has a global counterpart with exactly the same two indexed local strings and the same absolute original-letter endpoint.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Restriction stability of the physical anchors under the shared recompression passes.

import Definitions.hex_e8.hex_90.Def_DynApproxIdx_Main_ClippedAnchorEdges

namespace DynApproxIdx.Main

open DynApproxIdx.Main.ClippedAnchor

theorem clipped_fragment_edge_anchors (h alpha reach : ℕ) (ops : List FragmentPass)
    (A X B : List ℕ) (global localLayer : ℕ→List ParseSymbol)
    (pg : CompressionPath global 0 ops) (pc : CompressionPath localLayer 0 ops)
    (g0 : global 0=(A++X++B).map ParseSymbol.letter) (c0 : localLayer 0=X.map ParseSymbol.letter)
    (fit : h ≤ ops.length) :
    let localTokens:=localLayer h
    let globalTokens:=global h
    let edges:=centers localTokens h alpha reach
    edges.length ≤ (2*(h+reach+1))*(2*(alpha+1)) ∧
    ∀ i < localTokens.length, RunBoundaryAnchor localTokens i alpha →
      endpoint localTokens i ∈ edges ∨
      ∃ j < globalTokens.length, RunBoundaryAnchor globalTokens j alpha ∧
        endpoint globalTokens j=A.length+endpoint localTokens i ∧
        runAnchorWords globalTokens j reach=runAnchorWords localTokens i reach := by sorry

end DynApproxIdx.Main
