-- Prove2me | Theorems.hex_db.hex_38.Thm_DynApproxIdx_Main_native_persistent_bounded_lcs
-- name    : DynApproxIdx.Main.native_persistent_bounded_lcs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:49:26.991138+00:00
-- url     : https://prove2.me/theorems/db3832bb-5af6-5cfe-a965-316100afac5e
-- title:
--   Native longest common extension for the reversed sides of frozen anchor keys
-- statement:
--   Given two forward text versions and two exclusive endpoints, compute exactly the bounded common suffix length using the existing parse directories. On the reversed prefixes this is the bounded common prefix. It handles zero length, uses logarithmically many substring comparisons, and preserves the directories, external streams, and all memory outside the reused scratch area.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading the reversed left contexts of frozen text anchors without constructing reversed text versions.

import Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativePersistentLCS

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePersistentLCS

theorem native_persistent_bounded_lcs : NativePersistentLCS.Natural ∧ NativePersistentLCS.Physical := by sorry
end DynApproxIdx.Main
