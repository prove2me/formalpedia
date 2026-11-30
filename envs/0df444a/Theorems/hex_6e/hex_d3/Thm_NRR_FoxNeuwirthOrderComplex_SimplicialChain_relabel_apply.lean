-- Prove2me | Theorems.hex_6e.hex_d3.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_relabel_apply
-- name    : NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:30.17249+00:00
-- url     : https://prove2.me/theorems/6ed330d5-f6a0-582c-9d93-e55e228ca009
-- title:
--   Simplicial Chain: relabel apply
-- statement:
--   The Simplicial Chain construction uses the relabel apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L143-L147
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L143-L147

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
open NRR.FoxNeuwirthOrderComplex.SimplicialChain
noncomputable section
variable {R : Type*} [CommRing R]

theorem NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_apply
    (sigma : Equiv.Perm (Fin p))
    (chain : SimplicialChain R p d) (s : Simplex p d) :
    relabel sigma chain s = chain (s.relabel sigma.symm) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_apply
