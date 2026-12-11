-- Prove2me | Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
-- name    : DynApproxIdx.Main.native_faithful_built_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:14:24.764305+00:00
-- url     : https://prove2.me/theorems/d2a70c1f-fcf8-5b75-9f60-7487689b2f1b
-- title:
--   The replacement dictionary built from emitted rows is sound and lists exactly their entries
-- statement:
--   The replacement dictionary built by prepending the entries of emitted rows is a sound measured sequence whose entries are exactly the entries of the rows in order; in particular it is faithful whenever every row's entry is.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulRows

theorem native_faithful_built_rows : NativeFaithfulRows.Spec := by sorry
end DynApproxIdx.Main
