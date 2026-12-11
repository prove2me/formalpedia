-- Prove2me | Theorems.hex_7d.hex_cd.Thm_DynApproxIdx_Main_native_merge_frozen_record_offsets
-- name    : DynApproxIdx.Main.native_merge_frozen_record_offsets
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:42:13.86554+00:00
-- url     : https://prove2.me/theorems/7dcdc84f-e36f-5a53-990e-cb1643f47a2e
-- title:
--   Merge frozen records using their physical coordinate fields
-- statement:
--   The RAM merges reference-offset arrays using the stored coordinates and preserves the immutable packed source. Decoding the result gives the exact abstract merge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ab.hex_03.Def_DynApproxIdx_Main_NativeMergeFrozenRecords

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeMergeFrozenRecords

theorem native_merge_frozen_record_offsets : NativeMergeFrozenRecords.Spec := by sorry
end DynApproxIdx.Main
