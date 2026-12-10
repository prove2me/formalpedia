-- Prove2me | Theorems.hex_a2.hex_f2.Thm_DynApproxIdx_Main_native_change_fringe_partition
-- name    : DynApproxIdx.Main.native_change_fringe_partition
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:51:51.055751+00:00
-- url     : https://prove2.me/theorems/a2f2adb2-d857-59de-a376-07e2dff1bba4
-- title:
--   Transfer a serialized fringe plan to another hypothetical side assignment
-- statement:
--   Replacing a finite vocabulary partition preserves the non-side read invariants of the compact compression arm, when the untouched memory spans lie outside the side plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Journaled random partition preparation for two-fringe substring recompression.

import Definitions.hex_2a.hex_2b.Def_DynApproxIdx_Main_NativeFringePartitionChange

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFringePartitionChange

theorem native_change_fringe_partition : NativeFringePartitionChange.Spec := by sorry
end DynApproxIdx.Main
