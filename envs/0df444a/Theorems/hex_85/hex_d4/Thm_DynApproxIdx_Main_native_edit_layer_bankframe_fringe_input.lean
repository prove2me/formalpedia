-- Prove2me | Theorems.hex_85.hex_d4.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_fringe_input
-- name    : DynApproxIdx.Main.native_edit_layer_bankframe_fringe_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T19:27:52.421848+00:00
-- url     : https://prove2.me/theorems/85d46c3d-62c3-5f8b-a39f-ab00d4dd3592
-- title:
--   Bank selection preserves the full parse-image edit input
-- statement:
--   For a selected parse level whose dictionary records lie above the permanent source floor, selecting its patch bank preserves the entire dual-fringe precondition: edit controls, old and new input words, fringe side and width cells, arena health, root and lookup readiness, and dictionary placement.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217. Fixed-scale approximate indexing; memory framing of the edit-layer bank selector and high-water parse image.

import Definitions.hex_8f.hex_fb.Def_DynApproxIdx_Main_NativeEditLayerBankFrameFringeInput
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed
import Theorems.hex_63.hex_b4.Thm_DynApproxIdx_Main_native_transport_query_measured_health
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_6d.hex_e0.Thm_DynApproxIdx_Main_native_lookup_ready_frame
import Theorems.hex_61.hex_3a.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_windows

theorem DynApproxIdx.Main.native_edit_layer_bankframe_fringe_input : DynApproxIdx.Main.NativeEditLayerBankFrameFringeInput.Spec := by sorry
