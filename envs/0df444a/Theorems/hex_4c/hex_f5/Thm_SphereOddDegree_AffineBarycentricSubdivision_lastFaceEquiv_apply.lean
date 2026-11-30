-- Prove2me | Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
-- name    : SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:20:18.673623+00:00
-- url     : https://prove2.me/theorems/4cf586a2-6321-5a4a-a532-b2b5143f4f0e
-- title:
--   Affine Barycentric Subdivision: last Face Equiv apply
-- statement:
--   The Affine Barycentric Subdivision construction uses the last Face Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L268-L269
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L268-L269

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

theorem SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply (n : ℕ) (p : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    lastFaceEquiv n p = (extendLastPerm p.2).trans (insertLastPerm p.1) := by sorry

attribute [defeq] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
