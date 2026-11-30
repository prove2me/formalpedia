-- Prove2me | Theorems.hex_86.hex_db.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixVertex_internal_swap_reindex
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixVertex_internal_swap_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:23:51.577457+00:00
-- url     : https://prove2.me/theorems/86dbe7c4-8785-4331-a657-d7a19c770402
-- title:
--   Affine Barycentric Subdivision: prefix Vertex internal swap reindex
-- statement:
--   The Affine Barycentric Subdivision construction uses the prefix Vertex internal swap reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L93-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L93-L107

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixVertex_internal_swap_reindex {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (k : Fin (n + 2)) (hk : k ≠ Fin.castSucc i) :
    ∃ e : Equiv.Perm (Fin (k.val + 1)),
      ∀ t : Fin (k.val + 1),
        prefixVertex (n + 1) π k t =
          prefixVertex (n + 1)
            ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) k (e t) := by sorry
