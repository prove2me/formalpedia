-- Prove2me | Theorems.hex_d4.hex_3c.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_terminalCancellation
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.terminalCancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:16.832149+00:00
-- url     : https://prove2.me/theorems/d43c04c8-5c38-578c-bd60-156c5a571ae1
-- title:
--   Top Flag Subdivision: terminal Cancellation
-- statement:
--   Terminal deleted faces cancel modulo the prime.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L405-L447
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L405-L447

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.terminalCancellation (hp : Nat.Prime p) : TerminalCancellation hp := by sorry
