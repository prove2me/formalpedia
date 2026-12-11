-- Prove2me | Theorems.hex_98.hex_ce.Thm_DynApproxIdx_Main_native_build_errata_tail_span
-- name    : DynApproxIdx.Main.native_build_errata_tail_span
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:43:42.013748+00:00
-- url     : https://prove2.me/theorems/98ce0da9-43fc-5ea7-93e4-914c02d4ef07
-- title:
--   Build filtered tails for a physical symbol handle
-- statement:
--   Reads the actual rank span, drops the first symbol, skips exhausted source rows and keeps one-letter owners with empty tails.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bf.hex_c6.Def_DynApproxIdx_Main_NativeErrataTailSpan

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataTailSpan

theorem native_build_errata_tail_span : NativeErrataTailSpan.Spec := by sorry
end DynApproxIdx.Main
