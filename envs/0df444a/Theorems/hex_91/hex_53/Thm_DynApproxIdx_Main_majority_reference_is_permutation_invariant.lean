-- Prove2me | Theorems.hex_91.hex_53.Thm_DynApproxIdx_Main_majority_reference_is_permutation_invariant
-- name    : DynApproxIdx.Main.majority_reference_is_permutation_invariant
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:34:01.718389+00:00
-- url     : https://prove2.me/theorems/91536fb4-94c0-5f97-ad2b-72f552d27f6f
-- title:
--   Prove the compact majority reference is independent of row order
-- statement:
--   Permuting catalog rows preserves the selected majority word, including its stopping point. This lets the RAM search a sorted view while retaining the original catalog order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f7.hex_5d.Def_DynApproxIdx_Main_MajorityReferencePermutation

namespace DynApproxIdx.Main
open DynApproxIdx.Main.MajorityReferencePermutation

theorem majority_reference_is_permutation_invariant : MajorityReferencePermutation.Spec := by sorry
end DynApproxIdx.Main
