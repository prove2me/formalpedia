-- Prove2me | Theorems.hex_d3.hex_b0.Thm_DynApproxIdx_Main_native_good_prepared_name_extension
-- name    : DynApproxIdx.Main.native_good_prepared_name_extension
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T11:04:14.955887+00:00
-- url     : https://prove2.me/theorems/d3b08db3-9cfe-5dc3-bcad-b39636c17f5e
-- title:
--   Prepared edit buffers use a canonical name map extending the old vocabulary
-- statement:
--   Suppose a parse-level name map agrees with the canonical indices of the old letter vocabulary. Letter ingress appends new names to that vocabulary. Then there is a new canonical name map that preserves every old symbol's identifier, assigns the edited letter the identifier stored by ingress, and interprets both prepared edit buffers as source arrays over the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, connecting the stable parse dictionary to concrete prepared raw edit buffers.

import Definitions.hex_eb.hex_52.Def_DynApproxIdx_Main_NativeGoodPreparedNameExtension

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedNameExtension DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.OrderedNameTable

theorem native_good_prepared_name_extension : NativeGoodPreparedNameExtension.Spec := by sorry
end DynApproxIdx.Main
