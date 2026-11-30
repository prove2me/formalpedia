-- Prove2me | Theorems.hex_6a.hex_41.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:25:06.911421+00:00
-- url     : https://prove2.me/theorems/6a413eed-214f-4f1f-8ab6-6d4da57edb0a
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map eq of zero coord and prefix Barycenter eq
-- statement:
--   If two affine subdivision maps have the same prefix barycenters away from a
--   coordinate `i`, then they agree on the hyperface where the `i`-th barycentric
--   coordinate of the input is zero.
--
--   This is the generic linear-algebra lemma behind the internal adjacent-swap face
--   identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapFace.lean#L32-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapFace.lean#L32-L46

import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq {m : ℕ}
    (π π' : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) (x : Delta m)
    (hx : x i = 0)
    (hprefix : ∀ k : Fin (m + 1), k ≠ i →
      prefixBarycenter m π k = prefixBarycenter m π' k) :
    affineSubdivMap m π x = affineSubdivMap m π' x := by sorry
