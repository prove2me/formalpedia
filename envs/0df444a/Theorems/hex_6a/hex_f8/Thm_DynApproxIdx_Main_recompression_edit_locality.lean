-- Prove2me | Theorems.hex_6a.hex_f8.Thm_DynApproxIdx_Main_recompression_edit_locality
-- name    : DynApproxIdx.Main.recompression_edit_locality
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:03:18.51121+00:00
-- url     : https://prove2.me/theorems/6af869fe-9e78-5488-b213-69ab37ba1a34
-- title:
--   One contiguous edit changes at most four additional parse symbols per shared recompression round
-- statement:
--   For every sequence of shared partitions, recompressing two words that differ by a single consecutive replacement yields two outputs still differing by only one consecutive replacement. If the original old and new intervals have lengths at most u and v, after r full rounds their widths are at most u+4r and v+4r. The bound is independent of the original length, unchanged contexts, run arities, and selected partitions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, the RunCompress and HalfCompress operators and the local behavior of a fragment under concatenation or splitting. A deterministic stability bound for the actual shared operators.

import Definitions.hex_1d.hex_06.Def_DynApproxIdx_Main_ParseEditLocality

namespace DynApproxIdx.Main

theorem recompression_edit_locality (a b : List ParseSymbol) (u v : ℕ)
    (h : ParseEdit a b u v) (masks : List (Finset ParseSymbol)) :
    ParseEdit (parseRounds a masks) (parseRounds b masks)
      (u+4*masks.length) (v+4*masks.length) := by sorry

end DynApproxIdx.Main
