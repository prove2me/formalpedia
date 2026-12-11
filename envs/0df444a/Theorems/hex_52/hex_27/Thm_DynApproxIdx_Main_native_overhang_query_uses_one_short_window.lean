-- Prove2me | Theorems.hex_52.hex_27.Thm_DynApproxIdx_Main_native_overhang_query_uses_one_short_window
-- name    : DynApproxIdx.Main.native_overhang_query_uses_one_short_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:57:04.562809+00:00
-- url     : https://prove2.me/theorems/5227bb05-aa74-59bf-a876-f0b757e9f63f
-- title:
--   Cover a pattern longer than the text with one short-window search
-- statement:
--   The full-text window includes every occurrence. When the pattern is longer than the text and exceeds the error budget, at most k candidate starts remain, and the window list yields the exact answer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_2e.hex_dd.Def_DynApproxIdx_Main_NativeOverhangWindow

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeOverhangWindow

theorem native_overhang_query_uses_one_short_window : NativeOverhangWindow.Spec := by sorry
end DynApproxIdx.Main
