-- Prove2me | Theorems.hex_a7.hex_1c.Thm_DynApproxIdx_Main_native_all_script_start_match
-- name    : DynApproxIdx.Main.native_all_script_start_match
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T22:02:33.876115+00:00
-- url     : https://prove2.me/theorems/a71cba23-6d57-5876-950c-3189225a276b
-- title:
--   The native restart loop decides the full Hamming or edit predicate at a short-window candidate
-- statement:
--   The linked machine decides whether any legal Hamming or edit path succeeds from a given pair of starting offsets and bounded remaining lengths. It calculates the script population itself, restarts the persistent LCE path machine for every script, and returns a single Boolean even if many edit scripts certify the same text occurrence. Eight private words hold the common restart data, ordinal, population, and accumulated result. All input, output, parse directories, and unrelated memory are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9: verify the admissible starts of a bounded window using LCE-backed approximate matching. The ternary loop is a concrete implementation of the three bounded edit successors.

import Definitions.hex_5c.hex_c1.Def_DynApproxIdx_Main_NativeApproximateStart

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeApproximateStart

theorem native_all_script_start_match : NativeApproximateStart.Natural ∧ NativeApproximateStart.Physical := by sorry
end DynApproxIdx.Main
