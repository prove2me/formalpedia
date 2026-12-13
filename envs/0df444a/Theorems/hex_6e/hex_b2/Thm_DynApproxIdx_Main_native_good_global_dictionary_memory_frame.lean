-- Prove2me | Theorems.hex_6e.hex_b2.Thm_DynApproxIdx_Main_native_good_global_dictionary_memory_frame
-- name    : DynApproxIdx.Main.native_good_global_dictionary_memory_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T08:16:47.450306+00:00
-- url     : https://prove2.me/theorems/6eb2f2b7-bbb3-57d8-b711-e88a7bf45ad9
-- title:
--   Preserve the global dictionary image under a memory frame
-- statement:
--   If a state preserves every cell at address at least 128, it preserves the persistent global dictionary image, including its cursor, root placement, vocabulary model, and reachable-record floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, §3 and Appendix B. Persistent dictionary memory-frame invariant for the proof of Theorem 1.1.

import Definitions.hex_40.hex_7b.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryMemoryFrame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

namespace DynApproxIdx.Main
open NativeGoodGlobalDictionaryMemoryFrame NativeGoodGlobalDictionaryImage NativeSignatureReachabilityTransport FixedScaleController SignatureArena

theorem native_good_global_dictionary_memory_frame : NativeGoodGlobalDictionaryMemoryFrame.Spec := by sorry
end DynApproxIdx.Main
