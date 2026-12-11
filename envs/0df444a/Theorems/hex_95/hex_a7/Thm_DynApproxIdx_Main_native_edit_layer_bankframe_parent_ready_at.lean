-- Prove2me | Theorems.hex_95.hex_a7.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_parent_ready_at
-- name    : DynApproxIdx.Main.native_edit_layer_bankframe_parent_ready_at
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T20:13:24.486801+00:00
-- url     : https://prove2.me/theorems/95a7a1b8-ac72-5843-af38-fbf2eece22c2
-- title:
--   Bank selection preserves the origin-aware parent readiness of an edit layer
-- statement:
--   If a layer has its parse fringe input and high-water facts before bank selection, and buffer preparation establishes both the old-window readiness and the provenance-aware new-window readiness together with the old dictionary's source floor, then the fringe input transports through bank selection and yields the origin-aware ParentReadyAt callback required by the provenance-carrying edit runner.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_21.hex_86.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReadyAt

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditLayerBankFrameParentReadyAt

theorem native_edit_layer_bankframe_parent_ready_at : DynApproxIdx.Main.NativeEditLayerBankFrameParentReadyAt.Spec := by sorry
end DynApproxIdx.Main
