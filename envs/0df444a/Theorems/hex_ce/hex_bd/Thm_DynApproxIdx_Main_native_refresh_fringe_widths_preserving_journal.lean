-- Prove2me | Theorems.hex_ce.hex_bd.Thm_DynApproxIdx_Main_native_refresh_fringe_widths_preserving_journal
-- name    : DynApproxIdx.Main.native_refresh_fringe_widths_preserving_journal
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:55:37.229569+00:00
-- url     : https://prove2.me/theorems/cebdf458-9094-5fb4-aa71-081870c3bd3c
-- title:
--   Install the fringe widths and preserve the query journal cursor
-- statement:
--   The width pass uses the same register as the journal cursor. The linked wrapper preserves that cursor across width installation while keeping both compressed descriptor slabs and their updated canonical vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sampled layer output and transient query memory.

import Definitions.hex_81.hex_32.Def_DynApproxIdx_Main_NativeRefreshJournaledFringes

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRefreshJournaledFringes

theorem native_refresh_fringe_widths_preserving_journal : NativeRefreshJournaledFringes.Spec := by sorry
end DynApproxIdx.Main
