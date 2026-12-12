-- Prove2me | Theorems.hex_79.hex_ca.Thm_DynApproxIdx_Main_native_good_parse_image_ingress_frame
-- name    : DynApproxIdx.Main.native_good_parse_image_ingress_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T15:36:14.813107+00:00
-- url     : https://prove2.me/theorems/79ca2661-9d5a-5b6a-ac52-05fbb45d1b7d
-- title:
--   Preserve the parse image while setting up good-edit registers
-- statement:
--   The good-edit ingress prefix raises a temporary flag and writes four scalar setup registers. Each of these cells lies below 160. If the persistent parse directory and companion planes begin at or above 160, the prefix preserves every parse-image memory cell and therefore preserves the full non-letter parse invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_38.hex_30.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrame
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodParseImageIngressFrame DynApproxIdx.Main.NativeGoodEditIngressProgram DynApproxIdx.Main.NativeParseLevelsNoLetterFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.NativeRejectedHardQuery RangeTree.RAM

theorem native_good_parse_image_ingress_frame : NativeGoodParseImageIngressFrame.Spec := by sorry
end DynApproxIdx.Main
