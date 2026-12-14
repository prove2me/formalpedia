-- Prove2me | Theorems.hex_66.hex_8b.Thm_DynApproxIdx_Main_native_first_raw_ledger
-- name    : DynApproxIdx.Main.native_first_raw_ledger
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:50:38.164321+00:00
-- url     : https://prove2.me/theorems/668b606b-bcac-5d62-b2cb-32f55e73f5b7
-- title:
--   The fallback ledger after the first physical insertion
-- statement:
--   Let the first edit insert $a$ into the empty text and suppose the physical RAM endpoint matches its live raw tree and edit frame. With the prescribed cursor and capacity bounds and 32 spare setup cells in $X$, the endpoint satisfies the header for the one-letter text before commit and the full edit-indexed fallback ledger at edit count one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_3f.hex_62.Def_DynApproxIdx_Main_NativeFirstRawLedger

namespace DynApproxIdx.Main

theorem native_first_raw_ledger : NativeFirstRawLedger.Spec := by sorry

end DynApproxIdx.Main
