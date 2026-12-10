-- Prove2me | Theorems.hex_d5.hex_87.Thm_DynApproxIdx_Main_native_relay_both_serialized_patches
-- name    : DynApproxIdx.Main.native_relay_both_serialized_patches
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T18:28:49.691468+00:00
-- url     : https://prove2.me/theorems/d58764a7-b5fd-5eed-8c9c-620d5fcfab0f
-- title:
--   Carry both emitted patches into the next level and extend the width table
-- statement:
--   The two verified relays materialize both compact patch windows and the complete final width plane. The second relay preserves the compact data written by the first.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_d5.hex_8d.Def_DynApproxIdx_Main_NativeRelayPatchPair

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRelayPatchPair

theorem native_relay_both_serialized_patches : NativeRelayPatchPair.Spec := by sorry
end DynApproxIdx.Main
