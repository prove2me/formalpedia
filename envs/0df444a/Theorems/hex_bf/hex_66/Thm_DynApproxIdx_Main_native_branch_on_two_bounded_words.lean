-- Prove2me | Theorems.hex_bf.hex_66.Thm_DynApproxIdx_Main_native_branch_on_two_bounded_words
-- name    : DynApproxIdx.Main.native_branch_on_two_bounded_words
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:09:46.070686+00:00
-- url     : https://prove2.me/theorems/bf664469-ea54-5f25-b2a2-17b99e079820
-- title:
--   Branch on unsigned addresses whose difference fits the signed range
-- statement:
--   Three fixed instructions select either of two labels using two existing words. All other words, the tape position, and I/O are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_8c.hex_ff.Def_DynApproxIdx_Main_NativeBranchBoundedUnsigned

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeBranchBoundedUnsigned

theorem native_branch_on_two_bounded_words : NativeBranchBoundedUnsigned.Spec := by sorry
end DynApproxIdx.Main
