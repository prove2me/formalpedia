-- Prove2me | Theorems.hex_bb.hex_86.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_cycle_of_rankTwo
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.cycle_of_rankTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:02.040445+00:00
-- url     : https://prove2.me/theorems/bb86ae87-9134-535c-ba0d-9dd3ac27b342
-- title:
--   Top Flag Subdivision: cycle of rank Two
-- statement:
--   After terminal reindexing, only the rank-two internal pairing remains for the simplicial cycle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L455-L458
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L455-L458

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.cycle_of_rankTwo
    (hrank : RankTwoCancellationTheorem) :
    ∀ {p : Nat} (hp : Nat.Prime p), boundary hp = 0 := by sorry
