-- Prove2me | Theorems.hex_65.hex_ed.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_decorated_value_eq_of_decorated_chart_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.decorated_value_eq_of_decorated_chart_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:09.534893+00:00
-- url     : https://prove2.me/theorems/65edd4dc-0b58-5044-a3c5-d4e0dc7d1ee0
-- title:
--   Refined Chart Carrier Equivariant: decorated value eq of decorated chart eq
-- statement:
--   Symmetry-decorated refined affine values agree whenever the decorated chart points agree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L239-L288
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L239-L288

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.decorated_value_eq_of_decorated_chart_eq
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (hF : IsEquivariantCoordinateMap hp F)
    (q r : TopCell hp N)
    (g h : PrimeSymmetry hp)
    (w v : StandardSimplex (p - 1))
    (hpoint : g • chart hp N q (StandardSimplex.toDelta w) =
      h • chart hp N r (StandardSimplex.toDelta v)) :
    g • value hp N F q w = h • value hp N F r v := by sorry
