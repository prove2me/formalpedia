-- Prove2me | Theorems.hex_b4.hex_c5.Thm_NRR_FoxNeuwirthOrderComplex_Realization_xCoord_eq_of_minimal_sameBlock
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.xCoord_eq_of_minimal_sameBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:10.925388+00:00
-- url     : https://prove2.me/theorems/b4c55bd4-38bf-50da-b1a7-0f185aa4967c
-- title:
--   Realization: x Coord eq of minimal same Block
-- statement:
--   A minimal support cell forces equality of first coordinates whenever the labels lie in one
--   block there.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexRealization.lean#L330-L347
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexRealization.lean#L330-L347

import Mathlib
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.xCoord_eq_of_minimal_sameBlock
    (x : Realization p) (c : BarredPermutation p)
    (hface : ∀ d, d ∈ x.support → c.IsFace d)
    {i j : Fin p} (hij : c.SameBlock i j) :
    x.xCoord i = x.xCoord j := by sorry
