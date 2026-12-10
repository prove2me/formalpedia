-- Prove2me | Theorems.hex_8a.hex_2e.Thm_DynApproxIdx_Main_native_refresh_substring_fringe_widths
-- name    : DynApproxIdx.Main.native_refresh_substring_fringe_widths
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:45:57.41856+00:00
-- url     : https://prove2.me/theorems/8a2e775f-224c-5898-bfa8-5f4adf97455e
-- title:
--   Install the original-letter widths of every newly interned substring symbol
-- statement:
--   Given the two compact output slabs of a physical substring layer, a word RAM visits each descriptor, stores its original-letter width at the corresponding canonical name, and keeps both slabs intact. The pass establishes the width invariant for the whole extended vocabulary in three steps per output row plus seven fixed steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Canonical symbol widths during substring recompression.

import Definitions.hex_dd.hex_07.Def_DynApproxIdx_Main_NativeRefreshFringeWidths

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRefreshFringeWidths

theorem native_refresh_substring_fringe_widths : NativeRefreshFringeWidths.Spec := by sorry
end DynApproxIdx.Main
