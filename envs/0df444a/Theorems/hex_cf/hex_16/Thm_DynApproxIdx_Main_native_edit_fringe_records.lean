-- Prove2me | Theorems.hex_cf.hex_16.Thm_DynApproxIdx_Main_native_edit_fringe_records
-- name    : DynApproxIdx.Main.native_edit_fringe_records
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:27:26.939731+00:00
-- url     : https://prove2.me/theorems/cf16d0cd-8db1-5c6f-b909-f60518fb6922
-- title:
--   Word-RAM edit contexts yield the exact compact parent patch and the two physical fringe tokens
-- statement:
--   The routine reads the two retained sides of an edit in a shared-recompression level. From those summaries it computes the exact start of the parent patch, the optional left and right canonical IDs, and both external run multiplicities. At most one representative token from each side is materialized in a six-word reserve around the changed middle. Empty trees, edits at either boundary, and clipped ranks are included. Both run and half-compression modes agree with their ordinary lexical definitions. The scans take O(log n) pointer-machine steps on a balanced tree and reuse two constant-size scratch blocks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, bounded fringe materialization in dynamic recompression edits.

import Definitions.hex_29.hex_c7.Def_DynApproxIdx_Main_NativeEditFringes

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditFringes

theorem native_edit_fringe_records : NativeEditFringesSpec ∧ NativeFringeBufferSpec ∧ NamedFringesSpec := by sorry
end DynApproxIdx.Main
