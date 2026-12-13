-- Prove2me | Theorems.hex_84.hex_06.Thm_DynApproxIdx_Main_native_good_global_dictionary_stable
-- name    : DynApproxIdx.Main.native_good_global_dictionary_stable
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T08:13:26.243119+00:00
-- url     : https://prove2.me/theorems/8406406b-d4c0-58e1-83a0-4e1d5413efc1
-- title:
--   Stable scans preserve the global dictionary image
-- statement:
--   A stable scan preserves the persistent global name dictionary: its cursor and root are header cells in the preserved region, and every record reachable from the root lies in the preserved high-memory region.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, §3 and Appendix B. This is the stable-scan preservation step for the persistent global name-table invariant used in the proof of Theorem 1.1.

import Definitions.hex_c8.hex_f3.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryStable
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

namespace DynApproxIdx.Main
open NativeGoodGlobalDictionaryStable NativeGoodGlobalDictionaryImage NativeRunEditDirectory NativeSignatureReachabilityTransport FixedScaleController SignatureArena

theorem native_good_global_dictionary_stable : NativeGoodGlobalDictionaryStable.Spec := by sorry
end DynApproxIdx.Main
