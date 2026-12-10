-- Prove2me | Theorems.hex_76.hex_fd.Thm_DynApproxIdx_Main_native_load_serialized_patch_window
-- name    : DynApproxIdx.Main.native_load_serialized_patch_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T18:20:15.38391+00:00
-- url     : https://prove2.me/theorems/76fd9930-2517-557a-b936-a12d5db0c0e1
-- title:
--   Load the old or new compact edit window for patch emission
-- statement:
--   The control words identify the selected compact edit span, the persistent dictionary and the output reservation. The load reestablishes the patch-emission input, preserves both stored boundary multiplicities, and can save the parent rank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_cc.hex_95.Def_DynApproxIdx_Main_NativePatchWindowLoad

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePatchWindowLoad

theorem native_load_serialized_patch_window : NativePatchWindowLoad.Spec := by sorry
end DynApproxIdx.Main
