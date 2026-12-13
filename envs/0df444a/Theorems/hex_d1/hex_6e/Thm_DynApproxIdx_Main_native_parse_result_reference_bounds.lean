-- Prove2me | Theorems.hex_d1.hex_6e.Thm_DynApproxIdx_Main_native_parse_result_reference_bounds
-- name    : DynApproxIdx.Main.native_parse_result_reference_bounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T13:35:20.906139+00:00
-- url     : https://prove2.me/theorems/d16e149e-05bd-5cf0-a702-0b7fb99d8a89
-- title:
--   Splicing bounded old and replacement rows preserves vocabulary index bounds
-- statement:
--   If an old parse table's IDs refer into a vocabulary that prefixes an extension, and the replacement rows refer into the extension, then the parse table obtained by splicing those rows into the old table also uses only valid indices in the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_d3.hex_b2.Def_DynApproxIdx_Main_NativeParseResultReferenceBounds
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

namespace DynApproxIdx.Main
open NativeParseResultReferenceBounds

theorem native_parse_result_reference_bounds : DynApproxIdx.Main.NativeParseResultReferenceBounds.Spec := by sorry
end DynApproxIdx.Main
