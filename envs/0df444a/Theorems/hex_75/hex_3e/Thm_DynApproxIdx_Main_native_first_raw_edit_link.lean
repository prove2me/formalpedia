-- Prove2me | Theorems.hex_75.hex_3e.Thm_DynApproxIdx_Main_native_first_raw_edit_link
-- name    : DynApproxIdx.Main.native_first_raw_edit_link
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:50:49.845912+00:00
-- url     : https://prove2.me/theorems/753e87d1-b334-5200-ac88-db59142e97a5
-- title:
--   The first raw insertion on the bit-vector RAM
-- statement:
--   An installed fixed command realizes the bounded first insertion on the word RAM under the entry and word width hypotheses. Its endpoint exposes the dictionary root and the raw image. The trace preserves input, output and the protected heap cells, and bounds the program counter, time, occupied space and coin cursor at every prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_32.hex_c7.Def_DynApproxIdx_Main_NativeFirstRawEditLink

namespace DynApproxIdx.Main

theorem native_first_raw_edit_link : NativeFirstRawEditLink.Spec := by sorry

end DynApproxIdx.Main
