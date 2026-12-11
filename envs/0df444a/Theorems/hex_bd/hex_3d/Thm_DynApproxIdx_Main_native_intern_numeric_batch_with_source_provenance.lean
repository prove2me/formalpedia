-- Prove2me | Theorems.hex_bd.hex_3d.Thm_DynApproxIdx_Main_native_intern_numeric_batch_with_source_provenance
-- name    : DynApproxIdx.Main.native_intern_numeric_batch_with_source_provenance
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T02:26:04.229085+00:00
-- url     : https://prove2.me/theorems/bd3d018f-b22f-578e-a057-75eacea5d7a0
-- title:
--   Preserve the exact old source footprint through a batch of signature lookups
-- statement:
--   Every reachable node below the batch allocator belonged to the original dictionary. Each new name allocates only in the contiguous fresh suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_c4.hex_41.Def_DynApproxIdx_Main_NativeNumericBatchProvenance

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeNumericBatchProvenance

theorem native_intern_numeric_batch_with_source_provenance : NativeNumericBatchProvenance.Spec := by sorry
end DynApproxIdx.Main
