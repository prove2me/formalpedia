-- Prove2me | Theorems.hex_b0.hex_f7.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_exists_positive_norm_margin
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_positive_norm_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:28.399105+00:00
-- url     : https://prove2.me/theorems/b0f7bd2c-3e3b-520a-a44c-461bcc85ea32
-- title:
--   Refined Affine Map: exists positive norm margin
-- statement:
--   A uniform positive lower bound for the norm of a zero-free continuous map on the compact
--   realization.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L42-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L42-L52

import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_positive_norm_margin
    (F : ContinuousCoordinateMap p)
    (hF : ∀ x : Realization p, F x ≠ 0) :
    ∃ m : Real, 0 < m ∧ ∀ x : Realization p, m ≤ ‖F x‖ := by sorry
