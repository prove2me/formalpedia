-- Prove2me | Theorems.hex_d4.hex_30.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_eq_of_prefix_reindex
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_eq_of_prefix_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:23:39.170412+00:00
-- url     : https://prove2.me/theorems/d4301ccc-cb62-4201-abe2-b412dbddd8da
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter eq of prefix reindex
-- statement:
--   If two maps out of the prefix domain differ only by a permutation of that
--    domain, then the corresponding prefix barycenters are equal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L47-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L47-L69

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_eq_of_prefix_reindex {n : ℕ}
    {π π' : Equiv.Perm (Fin (n + 1))} {k : Fin (n + 1)}
    (e : Equiv.Perm (Fin (k.val + 1)))
    (h : ∀ t : Fin (k.val + 1),
      prefixVertex n π k t = prefixVertex n π' k (e t)) :
    prefixBarycenter n π k = prefixBarycenter n π' k := by sorry
