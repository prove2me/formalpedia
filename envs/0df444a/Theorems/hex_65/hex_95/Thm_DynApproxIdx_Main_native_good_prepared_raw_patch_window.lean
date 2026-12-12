-- Prove2me | Theorems.hex_65.hex_95.Thm_DynApproxIdx_Main_native_good_prepared_raw_patch_window
-- name    : DynApproxIdx.Main.native_good_prepared_raw_patch_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T09:56:07.49442+00:00
-- url     : https://prove2.me/theorems/65958914-de7c-5b86-8127-23dd73adb3d0
-- title:
--   A prepared character edit occupies a one-sided unit-width window
-- statement:
--   For insertion or deletion of one character, the prepared old and new windows have lengths 0 and 1 in some order. The nonempty window stores the character identifier with unit width and a zero side bit at each position, while the buffers continue to represent the exact semantic edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, describing the prepared letter ingress buffers used by the first parse repair.

import Definitions.hex_8e.hex_65.Def_DynApproxIdx_Main_NativeGoodPreparedRawPatchWindow

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedRawPatchWindow DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.LocalParseSplice

theorem native_good_prepared_raw_patch_window : NativeGoodPreparedRawPatchWindow.Spec := by sorry
end DynApproxIdx.Main
