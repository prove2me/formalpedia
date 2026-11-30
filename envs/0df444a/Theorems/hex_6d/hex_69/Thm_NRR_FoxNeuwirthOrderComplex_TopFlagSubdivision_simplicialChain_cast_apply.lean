-- Prove2me | Theorems.hex_6d.hex_69.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_simplicialChain_cast_apply
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.simplicialChain_cast_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:32.225536+00:00
-- url     : https://prove2.me/theorems/6d6972e4-9892-5ff7-be81-c9d96595f4e1
-- title:
--   Top Flag Subdivision: simplicial Chain cast apply
-- statement:
--   Applying a dimension-transported simplicial chain equals the chain applied to the
--   transported simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L280-L283
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L280-L283

import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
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
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.simplicialChain_cast_apply {p d d' : Nat} (h : d = d')
    (f : SimplicialChain (ZMod p) p d) (w : Simplex p d') :
    (h ▸ f) w = f (h.symm ▸ w) := by sorry
