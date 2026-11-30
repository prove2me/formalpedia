-- Prove2me | Theorems.hex_b2.hex_f0.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_StableRegularApproximation_positive_coordinate
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.StableRegularApproximation.positive_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:27:35.230342+00:00
-- url     : https://prove2.me/theorems/b2f07a82-c688-597f-8dde-817fa16f1e22
-- title:
--   Stable Regular Approximation: positive coordinate
-- statement:
--   A positive-ray intersection of a stable approximation cannot have a zero barycentric
--   coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RegularApproximationStability.lean#L64-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RegularApproximationStability.lean#L64-L79

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.StableRegularApproximation

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.StableRegularApproximation.positive_coordinate
    {hp : Nat.Prime p} {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F)
    (q : TopCell hp A.toRegularApproximation.level)
    (w : StandardSimplex (p - 1))
    (hdev : ∀ r : Fin (p - 1),
      value hp A.toRegularApproximation.level A.toRegularApproximation.map q w
          (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        value hp A.toRegularApproximation.level A.toRegularApproximation.map q w
          (ReferenceAffineOrbitCount.lastLabel hp))
    (hmean : 0 < coordinateMean hp.pos
      (value hp A.toRegularApproximation.level A.toRegularApproximation.map q w))
    (i : Fin p) :
    0 < w (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i) := by sorry
