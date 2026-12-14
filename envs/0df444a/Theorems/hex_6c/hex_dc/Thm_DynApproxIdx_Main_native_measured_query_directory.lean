-- Prove2me | Theorems.hex_6c.hex_dc.Thm_DynApproxIdx_Main_native_measured_query_directory
-- name    : DynApproxIdx.Main.native_measured_query_directory
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:41:03.922979+00:00
-- url     : https://prove2.me/theorems/6cdcbe21-3edd-5b75-a499-27224eb47247
-- title:
--   Paired query directory from persistent and transient measured parse trees
-- statement:
--   Let $H$ be the common parse height. Assume the persistent directory represents the successive text layers and the query rows retain their measured child pointers and summaries. With the same name map and partition schedule, and valid terminal identifiers for both parses, the machine memory represents a paired directory of exactly $H$ rounds for the literal-slice matcher.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_f4.hex_c5.Def_DynApproxIdx_Main_NativeMeasuredQueryDirectory

namespace DynApproxIdx.Main

theorem native_measured_query_directory : NativeMeasuredQueryDirectory.Spec := by sorry

end DynApproxIdx.Main
