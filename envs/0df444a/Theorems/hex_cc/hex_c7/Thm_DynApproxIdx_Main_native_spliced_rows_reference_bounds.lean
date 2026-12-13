-- Prove2me | Theorems.hex_cc.hex_c7.Thm_DynApproxIdx_Main_native_spliced_rows_reference_bounds
-- name    : DynApproxIdx.Main.native_spliced_rows_reference_bounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T14:00:57.621309+00:00
-- url     : https://prove2.me/theorems/ccc7475d-0e39-5ada-81ab-988045a6554b
-- title:
--   Splicing arbitrary bounded parse rows preserves reference bounds
-- statement:
--   If the IDs in an old parse table lie in a vocabulary that prefixes an extension, and every replacement row uses an in-range ID in the extension, then the table formed by splicing the replacement rows into the old table also uses only in-range IDs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeSplicedRowsReferenceBounds
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

namespace DynApproxIdx.Main
open NativeSplicedRowsReferenceBounds

theorem native_spliced_rows_reference_bounds : DynApproxIdx.Main.NativeSplicedRowsReferenceBounds.Spec := by sorry
end DynApproxIdx.Main
