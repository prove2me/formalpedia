-- Prove2me | Theorems.hex_9b.hex_0b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPLPositiveRay_stableObstructionValue_homotopy
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.stableObstructionValue_homotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:53.424286+00:00
-- url     : https://prove2.me/theorems/9b0ba980-0aad-5283-8733-393ef47d2bc7
-- title:
--   Equivariant PLPositive Ray: stable Obstruction Value homotopy
-- statement:
--   Stable obstruction values are invariant under zero-free equivariant homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L72-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L72-L79

import Definitions.hex_c6.hex_e7.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZeroFreeMaps
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_d0.hex_72.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableObstructionCount
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
variable {p : Nat}
open EquivariantCoordinateHomotopy
open EquivariantPrismStableRelativeBoundary
open RefinedAffineMap

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.stableObstructionValue_homotopy
    (HPL : StableHomotopyInvarianceTheorem)
    (hp : Nat.Prime p) {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁) :
    stableObstructionValue hp F₀ = stableObstructionValue hp F₁ := by sorry
