-- Prove2me | Theorems.hex_d7.hex_29.Thm_DynApproxIdx_Main_native_good_edit_letter_start
-- name    : DynApproxIdx.Main.native_good_edit_letter_start
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T01:27:44.278597+00:00
-- url     : https://prove2.me/theorems/d7295696-1036-52ce-89a4-7b84400274d1
-- title:
--   Good-live ingress seeds the letter-edit runner at its selected middle buffer
-- statement:
--   The five-command good-edit ingress prefix establishes the exact letter-ingress state required by the measured edit runner, while preserving the old and new window-pointer cells. Taking both window bases at the selected middle buffer makes the mode-dependent middle pointer agree with the runner's required pointer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, dynamic dictionary and local parse repair construction.

import Definitions.hex_e2.hex_e1.Def_DynApproxIdx_Main_NativeGoodEditLetterStart

namespace DynApproxIdx.Main
open RangeTree.RAM NativeLetterIngress NativeRawBaseEdit NativeRejectedLive NativeGoodEditIngress NativeGoodEditLetterStart NativeRejectedHardQuery NativeFallbackEditFrame NativeRunRejectedEdit DualPatchFringes NativeEnterRejectedMode FixedScaleController

theorem native_good_edit_letter_start : NativeGoodEditLetterStart.Spec := by sorry
end DynApproxIdx.Main
