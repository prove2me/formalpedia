-- Prove2me | Theorems.hex_65.hex_b2.Thm_DynApproxIdx_Main_native_build_transient_query_base_tree
-- name    : DynApproxIdx.Main.native_build_transient_query_base_tree
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:54:42.620663+00:00
-- url     : https://prove2.me/theorems/65b2dad6-da4b-5b73-ae25-f1a6f9e1553b
-- title:
--   Build the transient query base from its actual interned descriptors
-- statement:
--   The native code preserves the temporary dictionary pointer and builds a balanced leaf-order representation of the raw query. The resulting tree spells the pattern under the extended shared vocabulary and leaves the original raw pattern unchanged.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeBuildQueryBase

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeBuildQueryBase

theorem native_build_transient_query_base_tree : NativeBuildQueryBase.Spec := by sorry
end DynApproxIdx.Main
