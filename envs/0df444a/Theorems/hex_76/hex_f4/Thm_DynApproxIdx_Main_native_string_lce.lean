-- Prove2me | Theorems.hex_76.hex_f4.Thm_DynApproxIdx_Main_native_string_lce
-- name    : DynApproxIdx.Main.native_string_lce
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:54:04.752218+00:00
-- url     : https://prove2.me/theorems/76f43777-7144-5ab8-96e2-b88e08db99f6
-- title:
--   Full suffix LCE from bounded native persistent parse searches
-- statement:
--   Assume NativePersistentLCE.Physical. For a resolved pair of compatible persistent parse directories, clipping two arbitrary oracle offsets and setting the limit to the shorter remaining length yields the exact suffix LCE, including its equivalence to equality of all legal prefix lengths. The native result agrees with the static oracle instruction. For D rows, depth H and L bits in the common limit, time is bounded by a fixed constant times ((384(H+1)+150)D+26)L+3, preserving the physical frame and prefix bounds.
-- source:
--   Derived interface lemma for Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, Section 7. Lean contracts NativePersistentLCE and StaticErrataOracleIndex.

import Definitions.hex_4e.hex_43.Def_DynApproxIdx_Main_NativeStringCalls

theorem DynApproxIdx.Main.native_string_lce : DynApproxIdx.Main.NativeStringCalls.Common := by sorry
