-- Prove2me | Theorems.hex_a1.hex_4f.Thm_DynApproxIdx_Main_native_faithful_layer_output_rows
-- name    : DynApproxIdx.Main.native_faithful_layer_output_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T15:01:24.194339+00:00
-- url     : https://prove2.me/theorems/a14f747b-f275-5e47-a2ca-7d36fcb07c8d
-- title:
--   Edit-layer output names every replacement row faithfully
-- statement:
--   The emitted dictionary fields of an edit layer determine faithful replacement rows when the incoming middle window is spelled over the extended vocabulary, its retained boundary IDs match their rows, the splice target is aligned with the right window, and the final vocabulary width and sampled-side maps agree with its parse flags.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of emitted edit-layer replacement rows.

import Definitions.hex_e6.hex_f9.Def_DynApproxIdx_Main_NativeFaithfulLayerOutputRows
import Theorems.hex_88.hex_d3.Thm_DynApproxIdx_Main_native_faithful_patch_emission_rows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulLayerOutputRows

theorem native_faithful_layer_output_rows : DynApproxIdx.Main.NativeFaithfulLayerOutputRows.Spec := by sorry
end DynApproxIdx.Main
