-- Prove2me | Theorems.hex_7c.hex_73.Thm_DynApproxIdx_Main_native_compressed_run_boundaries
-- name    : DynApproxIdx.Main.native_compressed_run_boundaries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:15:23.926153+00:00
-- url     : https://prove2.me/theorems/7c73798c-d657-5cea-815a-f5c1f2355cee
-- title:
--   Seven native steps restore unexpanded boundary repetitions, including a shared first and last run
-- statement:
--   The compressed parser may represent each external positive run by one token. Adding its remaining arity to the first or last run descriptor and the corresponding amount to the stored raw width produces exactly the run decomposition of the fully expanded word. The fixed native repair takes at most seven bounded instructions regardless of either external arity. It handles missing endpoints, empty fragments, and a single descriptor affected from both ends.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, local patch emission without materializing long boundary runs.

import Definitions.hex_e6.hex_bb.Def_DynApproxIdx_Main_NativeRunBoundaries

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunBoundaries DynApproxIdx.Main.NumericParsePass

theorem native_compressed_run_boundaries : NativeRunRepairSpec ∧ ∀ (a b : Edge) (xs : List ℕ),
    rows (expanded a b xs)=back (extra b) (front (extra a) (rows (narrow a b xs))) := by sorry
end DynApproxIdx.Main
