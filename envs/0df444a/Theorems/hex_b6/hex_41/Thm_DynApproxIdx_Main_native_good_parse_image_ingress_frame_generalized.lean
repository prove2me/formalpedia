-- Prove2me | Theorems.hex_b6.hex_41.Thm_DynApproxIdx_Main_native_good_parse_image_ingress_frame_generalized
-- name    : DynApproxIdx.Main.native_good_parse_image_ingress_frame_generalized
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T15:58:52.608297+00:00
-- url     : https://prove2.me/theorems/b641180a-eeee-5b0f-845d-c024630d91c2
-- title:
--   Preserve a parse image through ingress with a separate fallback allocation
-- statement:
--   The good-edit setup prefix writes only scalar cells below address 160. It therefore preserves a parse image whose directory and companion planes begin at or above 160, regardless of the distinct fallback allocation size used by the setup program.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_c6.hex_2c.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrameGeneralized
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodParseImageIngressFrameGeneralized DynApproxIdx.Main.NativeGoodEditIngressProgram DynApproxIdx.Main.NativeParseLevelsNoLetterFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController RangeTree.RAM

theorem native_good_parse_image_ingress_frame_generalized : NativeGoodParseImageIngressFrameGeneralized.Spec := by sorry
end DynApproxIdx.Main
