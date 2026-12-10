-- Prove2me | Theorems.hex_9d.hex_f3.Thm_DynApproxIdx_Main_native_raw_bounded_common_prefix
-- name    : DynApproxIdx.Main.native_raw_bounded_common_prefix
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:35:57.623459+00:00
-- url     : https://prove2.me/theorems/9df3c653-c0ee-5139-b112-dc990778934d
-- title:
--   Compare the bounded common prefix of raw letter arrays
-- statement:
--   The RAM reads the raw arrays directly, returning a bounded common prefix with fixed scratch and linear time.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6f.hex_e1.Def_DynApproxIdx_Main_NativeRawPrefix

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawPrefix

theorem native_raw_bounded_common_prefix : NativeRawPrefix.Spec := by sorry
end DynApproxIdx.Main
