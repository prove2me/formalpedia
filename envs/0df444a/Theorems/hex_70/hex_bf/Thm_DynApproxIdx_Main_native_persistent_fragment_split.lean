-- Prove2me | Theorems.hex_70.hex_bf.Thm_DynApproxIdx_Main_native_persistent_fragment_split
-- name    : DynApproxIdx.Main.native_persistent_fragment_split
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:24:46.160552+00:00
-- url     : https://prove2.me/theorems/70bf9c30-8150-5655-a84b-3eb734145a5e
-- title:
--   Persistent native boundary reads recover two canonical arms and a normalized next interval
-- statement:
--   Consider a slice [l,r) of a persistent compressed parse row under its next run or half-compression pass. The native program returns the two canonical boundary symbols and their arities, even when both endpoint reads touch the same run, and an in-bounds parent-row interval equal to the compressed interior. It uses at most 192(h+1)+51 abstract instructions for a source tree of height h, leaving input, output, and unrelated storage intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 4–5 and 9: identifying canonical fragment arms and comparing indexed literal slices along a parse.

import Definitions.hex_ec.hex_67.Def_DynApproxIdx_Main_NativeFragmentSplit

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFragmentSplit

theorem native_persistent_fragment_split : NativeFragmentSplit.Specification := by sorry
end DynApproxIdx.Main
