-- Prove2me | Theorems.hex_ae.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_internalSwap_involutive
-- name    : SphereOddDegree.AffineBarycentricSubdivision.internalSwap_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:34:19.519804+00:00
-- url     : https://prove2.me/theorems/aed2bbbe-4598-5cb1-a719-3607a7ad2e69
-- title:
--   Affine Barycentric Subdivision: internal Swap involutive
-- statement:
--   The Affine Barycentric Subdivision construction uses the internal Swap involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L273-L279
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L273-L279

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.internalSwap_involutive {n : ℕ} (i : Fin (n + 1)) :
    Function.Involutive
      (fun π : Equiv.Perm (Fin (n + 2)) =>
        (Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) := by sorry
