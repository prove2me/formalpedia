-- Prove2me | Theorems.hex_53.hex_75.Thm_DynApproxIdx_Main_native_first_raw_parse
-- name    : DynApproxIdx.Main.native_first_raw_parse
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:56:28.178091+00:00
-- url     : https://prove2.me/theorems/53758713-13d3-52a4-83e5-184541ac5cd9
-- title:
--   The initialized parse and fallback ledger after the first raw insertion
-- statement:
--   For a positive parse height with separated memory regions, the first insertion leaves the indexed header and empty measured parse intact while recording the singleton raw tree in the saved bank. The required geometric inequalities hold in particular for level parameter at most six, power at most one, scale at least two and total size parameter at least scale plus two.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_62.hex_3c.Def_DynApproxIdx_Main_NativeFirstRawParse

namespace DynApproxIdx.Main

theorem native_first_raw_parse : NativeFirstRawParse.Spec := by sorry

end DynApproxIdx.Main
