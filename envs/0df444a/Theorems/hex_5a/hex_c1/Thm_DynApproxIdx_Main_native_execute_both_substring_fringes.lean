-- Prove2me | Theorems.hex_5a.hex_c1.Thm_DynApproxIdx_Main_native_execute_both_substring_fringes
-- name    : DynApproxIdx.Main.native_execute_both_substring_fringes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:42:54.21838+00:00
-- url     : https://prove2.me/theorems/5ac1aef2-2471-5ecf-9653-3ee178474d09
-- title:
--   Execute both live substring fringes while preserving their buffers and shared canonical vocabulary
-- statement:
--   When a shared interior survives, the RAM executes two neighboring serialized fringe jobs with one scratch area and persistent name table. The right job sees every new name introduced by the left job, while the left result remains accessible and unchanged. The two output buffers and their counts survive at return. Only the sum of the compact input sizes enters the common space reservation and logarithmic work charge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sequential execution of a live two-fringe substring view.

import Definitions.hex_b7.hex_cb.Def_DynApproxIdx_Main_NativeSubstringJobPair

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeSubstringJobPair

theorem native_execute_both_substring_fringes : NativeSubstringJobPair.Spec := by sorry
end DynApproxIdx.Main
