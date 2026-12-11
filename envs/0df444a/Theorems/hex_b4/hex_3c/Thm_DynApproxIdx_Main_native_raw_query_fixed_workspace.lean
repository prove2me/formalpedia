-- Prove2me | Theorems.hex_b4.hex_3c.Thm_DynApproxIdx_Main_native_raw_query_fixed_workspace
-- name    : DynApproxIdx.Main.native_raw_query_fixed_workspace
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:41:40.414745+00:00
-- url     : https://prove2.me/theorems/b43cfa29-d1ea-56a4-a249-892ffd619cba
-- title:
--   Bound the space of the exact raw query at every instruction
-- statement:
--   The exact search can enumerate arbitrary numbers of scripts and positions while writing to only eight reserved words outside the register bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_02.hex_50.Def_DynApproxIdx_Main_NativeRawSearchSpace

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawSearchSpace

theorem native_raw_query_fixed_workspace : NativeRawSearchSpace.Spec := by sorry
end DynApproxIdx.Main
