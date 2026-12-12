-- Prove2me | Theorems.hex_96.hex_c1.Thm_DynApproxIdx_Main_native_good_first_edit_standard_parse_image
-- name    : DynApproxIdx.Main.native_good_first_edit_standard_parse_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T15:42:28.250795+00:00
-- url     : https://prove2.me/theorems/96c154b1-4ce6-5d1b-be27-5079e9b0981a
-- title:
--   Preserve the standard parse image through first-edit setup
-- statement:
--   Starting from a standard initialized parse image, the five scalar good-edit setup writes and a prepared raw edit preserve the image when the arena source cursor is separated from the edit allocations. This composes the setup-frame and standard prepared-frame results.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_89.hex_8a.Def_DynApproxIdx_Main_NativeGoodFirstEditStandardParseImage
import Theorems.hex_79.hex_ca.Thm_DynApproxIdx_Main_native_good_parse_image_ingress_frame
import Theorems.hex_19.hex_c2.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_standard_application

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodFirstEditStandardParseImage DynApproxIdx.Main.NativeGoodParseImageIngressFrame DynApproxIdx.Main.NativeGoodPreparedParseFrameStandardApplication DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.NativeEnterRejectedMode RangeTree.RAM

theorem native_good_first_edit_standard_parse_image : NativeGoodFirstEditStandardParseImage.Spec := by sorry
end DynApproxIdx.Main
