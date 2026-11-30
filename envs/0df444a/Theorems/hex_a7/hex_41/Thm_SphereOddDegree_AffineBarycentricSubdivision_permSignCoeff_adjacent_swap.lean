-- Prove2me | Theorems.hex_a7.hex_41.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSignCoeff_adjacent_swap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.permSignCoeff_adjacent_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:19:27.797872+00:00
-- url     : https://prove2.me/theorems/a741acf3-69f9-44cd-a6c6-fe824fb54744
-- title:
--   Affine Barycentric Subdivision: perm Sign Coeff adjacent swap
-- statement:
--   Coefficient-ring sign identity for the internal adjacent-swap cancellation.
--
--   This is the lemma needed to pair the internal boundary face coming from `π` with
--   that coming from the adjacent-swapped permutation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L68-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L68-L76

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
set_option autoImplicit true
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.permSignCoeff_adjacent_swap (R : Type) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    permSignCoeff R ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
      = - permSignCoeff R π := by sorry
