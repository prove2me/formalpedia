-- Prove2me | Theorems.hex_90.hex_bd.Thm_DynApproxIdx_Main_native_good_prepared_named_window_words
-- name    : DynApproxIdx.Main.native_good_prepared_named_window_words
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T10:25:37.026576+00:00
-- url     : https://prove2.me/theorems/90bd6f9d-1066-59e7-a802-c73e207aaed2
-- title:
--   Aligned parse names make prepared windows parser-ready
-- statement:
--   When the parse-level name of the edited letter is the identifier installed by raw letter ingress, the prepared old and new RAM windows are exactly the numeric source arrays for their symbol windows, using the ingress spelling widths and zero side bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, bridging raw edit buffers to parser source words under explicit identifier alignment.

import Definitions.hex_52.hex_fa.Def_DynApproxIdx_Main_NativeGoodPreparedNamedWindowWords

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedNamedWindowWords DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice

theorem native_good_prepared_named_window_words : NativeGoodPreparedNamedWindowWords.Spec := by sorry
end DynApproxIdx.Main
