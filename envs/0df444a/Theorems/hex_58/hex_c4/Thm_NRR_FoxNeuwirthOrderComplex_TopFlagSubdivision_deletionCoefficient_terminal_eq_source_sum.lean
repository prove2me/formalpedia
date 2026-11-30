-- Prove2me | Theorems.hex_58.hex_c4.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_deletionCoefficient_terminal_eq_source_sum
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.deletionCoefficient_terminal_eq_source_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:32.281543+00:00
-- url     : https://prove2.me/theorems/58c4f346-ef02-510d-b134-94ab98a3f241
-- title:
--   Top Flag Subdivision: deletion Coefficient terminal eq source sum
-- statement:
--   Reindex the terminal deletion sum by the actual terminal source subtype.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L375-L389
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L375-L389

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.deletionCoefficient_terminal_eq_source_sum
    (hp : Nat.Prime p) (target : Simplex p (p - 2)) :
    deletionCoefficient hp target (terminalIndex hp) =
      ∑ u : TerminalSource hp target,
        SimplicialChain.faceSign (R := ZMod p) (terminalIndex hp) *
          ((liftedTerminalChain hp) u.1) := by sorry
