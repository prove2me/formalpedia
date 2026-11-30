-- Prove2me | Theorems.hex_57.hex_ea.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_simplexValue_prime_smul
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.simplexValue_prime_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:07.032487+00:00
-- url     : https://prove2.me/theorems/57eacb0b-646b-5768-b481-b83cf73248ed
-- title:
--   Refined Chart Carrier Equivariant: simplex Value prime smul
-- statement:
--   Sampling an equivariant map after relabelling the whole refined simplex relabels the affine
--   interpolant by the same prime symmetry.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L225-L236
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L225-L236

import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open RefinedChartCarrierCore
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.simplexValue_prime_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (s : Simplex p (p - 1)) (N : Nat) (rho : RefinementWord p N)
    (F : ContinuousCoordinateMap p) (hF : IsEquivariantCoordinateMap hp F)
    (w : StandardSimplex (p - 1)) :
    simplexValue (g • s) N rho F w = g • simplexValue s N rho F w := by sorry
