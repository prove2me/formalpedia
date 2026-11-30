-- Prove2me | Theorems.hex_72.hex_90.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_spatialPoint_upper_coord
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.spatialPoint_upper_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:18:15.822339+00:00
-- url     : https://prove2.me/theorems/7290acf0-b635-586e-8fca-fde83270e564
-- title:
--   Relative Subdivision Cylinder Combinatorics: spatial Point upper coord
-- statement:
--   The Relative Subdivision Cylinder Combinatorics construction uses the spatial Point upper coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L250-L258
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L250-L258

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.spatialPoint_upper_coord
    (d : Nat) (pi : Equiv.Perm (Fin (d + 1)))
    (w : Delta (d + 1)) (c : Fin (d + 1)) :
    spatialPoint d (upperCell d pi) w c =
      w 0 * deltaBarycenter d c +
        ∑ i : Fin (d + 1), w i.succ * prefixBarycenter d pi i c := by sorry
