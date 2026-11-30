-- Prove2me | Theorems.hex_bc.hex_d8.Thm_NRR_FoxNeuwirthOrderComplex_FoxNeuwirthChain_extensionCancellation_of_internal_terminal
-- name    : NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.extensionCancellation_of_internal_terminal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:56.464742+00:00
-- url     : https://prove2.me/theorems/bcd8d376-2db0-57f4-ac1a-40a2fd6c389e
-- title:
--   Fox Neuwirth Chain: extension Cancellation of internal terminal
-- statement:
--   The two local cancellation statements cover every deletion position.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L289-L300
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L289-L300

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.extensionCancellation_of_internal_terminal
    (hp : Nat.Prime p)
    (hint : InternalExtensionCancellation hp)
    (hterminal : TerminalExtensionCancellation hp) :
    ∀ (target : Simplex p (p - 2)) (k : Fin ((p - 2) + 2)),
      extensionCoefficient hp target k = 0 := by sorry
