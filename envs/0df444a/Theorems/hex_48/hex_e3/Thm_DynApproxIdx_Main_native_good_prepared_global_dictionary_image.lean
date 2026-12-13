-- Prove2me | Theorems.hex_48.hex_e3.Thm_DynApproxIdx_Main_native_good_prepared_global_dictionary_image
-- name    : DynApproxIdx.Main.native_good_prepared_global_dictionary_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T07:50:16.97933+00:00
-- url     : https://prove2.me/theorems/48e32c98-fe26-52ff-8b2b-692bdc911c7d
-- title:
--   Preserve the placed global dictionary through buffer preparation
-- statement:
--   Buffer preparation leaves the shared allocation cursor and global dictionary root unchanged and preserves every global table record. Therefore the dictionary remains placed at the header root, modeled by the same vocabulary, with all reachable records above the safe-memory floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Global dictionary preparation invariant in the proof of Theorem 1.1.

import Definitions.hex_55.hex_cf.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryImage
import Theorems.hex_f6.hex_3e.Thm_DynApproxIdx_Main_native_good_prepared_global_dictionary_floor
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

namespace DynApproxIdx.Main
open NativeGoodPreparedGlobalDictionaryImage NativeGoodGlobalDictionaryImage NativeGoodPreparedGlobalDictionaryFloor NativePrepareEditPatchBuffers NativePatchWindowLoad NativeRunBoundaries NumericParsePass OrderedNameTable SignatureArena SignatureProvenance NativeSignatureReachabilityTransport FixedScaleController DualPatchFringes RangeTree.RAM

theorem native_good_prepared_global_dictionary_image : NativeGoodPreparedGlobalDictionaryImage.Spec := by sorry
end DynApproxIdx.Main
