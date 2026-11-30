-- Prove2me | Theorems.hex_4d.hex_55.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_apply_perm
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_apply_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:40.671923+00:00
-- url     : https://prove2.me/theorems/4d5521cd-bffb-5906-be2e-539f4d8b7299
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter apply perm
-- statement:
--   The Affine Barycentric Subdivision construction uses the prefix Barycenter apply perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L34-L50
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L34-L50

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_apply_perm
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (k r : Fin (n + 1)) :
    prefixBarycenter n pi k (pi r) =
      if r.1 <= k.1 then (k.1 + 1 : Real)⁻¹ else 0 := by sorry
