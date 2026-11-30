-- Prove2me | Theorems.hex_5d.hex_bb.Thm_SphereOddDegree_AffineBarycentricSubdivision_delta_val_eq_sum_smul_stdVerts
-- name    : SphereOddDegree.AffineBarycentricSubdivision.delta_val_eq_sum_smul_stdVerts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:09.173158+00:00
-- url     : https://prove2.me/theorems/5dbba08d-5960-590c-af2f-59620105184d
-- title:
--   Affine Barycentric Subdivision: delta val eq sum smul std Verts
-- statement:
--   The Affine Barycentric Subdivision construction uses the delta val eq sum smul std Verts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L491-L495
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L491-L495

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

theorem SphereOddDegree.AffineBarycentricSubdivision.delta_val_eq_sum_smul_stdVerts
    (n : Nat) (z : Delta n) :
    z.1 = ∑ i : Fin (n + 1), z i • BarycentricSubdivisionDiameter.stdVerts n i := by sorry
