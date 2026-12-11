-- Prove2me | Theorems.hex_ad.hex_94.Thm_DynApproxIdx_Main_native_edit_layer_origin_fit
-- name    : DynApproxIdx.Main.native_edit_layer_origin_fit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T19:22:20.907267+00:00
-- url     : https://prove2.me/theorems/ad941495-21aa-5240-bdfe-b84026c15ce3
-- title:
--   Compression keeps the parent buffer origin below the cut (corrected statement)
-- statement:
--   For any run or half-compression pass and any prefix ending before position R, the number of parent tokens used to form the patch buffer is less than R. Each compression pass is nonexpanding, and the origin subtracts the withheld left-fringe length, so it remains within the arena containing the cut.

import Definitions.hex_20.hex_19.Def_DynApproxIdx_Main_NativeEditLayerOriginFit

import Definitions.hex_20.hex_19.Def_DynApproxIdx_Main_NativeEditLayerOriginFit
namespace DynApproxIdx.Main
open NativeEditLayerOriginFit
theorem native_edit_layer_origin_fit : NativeEditLayerOriginFit.Spec := by sorry
end DynApproxIdx.Main
