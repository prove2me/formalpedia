-- Prove2me | Theorems.hex_61.hex_3a.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_windows
-- name    : DynApproxIdx.Main.native_edit_layer_bankframe_windows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T18:46:31.428359+00:00
-- url     : https://prove2.me/theorems/613ad62b-c0d5-5975-b39a-35f66f2c7d6c
-- title:
--   Patch-bank selection preserves the complete dual-fringe input data
-- statement:
--   The bank-selection stage changes only the two patch-window limits and preserves the remaining memory outside the low scratch region. Under a well-formed dual-fringe input, all edit-control words, the old and new token buffers, and the fringe edge cells remain valid after selecting the patch bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; memory framing of the edit-layer bank selector.

import Definitions.hex_b9.hex_f1.Def_DynApproxIdx_Main_NativeEditLayerBankFrameWindows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditLayerBankFrameWindows

theorem native_edit_layer_bankframe_windows : NativeEditLayerBankFrameWindows.Spec := by sorry
end DynApproxIdx.Main
