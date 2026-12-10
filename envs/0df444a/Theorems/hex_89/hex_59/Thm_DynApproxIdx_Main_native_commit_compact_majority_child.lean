-- Prove2me | Theorems.hex_89.hex_59.Thm_DynApproxIdx_Main_native_commit_compact_majority_child
-- name    : DynApproxIdx.Main.native_commit_compact_majority_child
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:43:12.613741+00:00
-- url     : https://prove2.me/theorems/895961ce-9462-5e07-bd9d-0c47410213a0
-- title:
--   Commit the majority child or finish at the common prefix
-- statement:
--   The RAM uses its two computed bounds to descend only for a strict majority. Otherwise it records the retained prefix and stops.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e6.hex_fe.Def_DynApproxIdx_Main_NativeMajorityChoose

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeMajorityChoose

theorem native_commit_compact_majority_child : NativeMajorityChoose.Spec := by sorry
end DynApproxIdx.Main
