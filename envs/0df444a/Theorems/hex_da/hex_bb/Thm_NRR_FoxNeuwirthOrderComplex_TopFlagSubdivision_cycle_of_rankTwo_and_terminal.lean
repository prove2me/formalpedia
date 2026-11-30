-- Prove2me | Theorems.hex_da.hex_bb.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_cycle_of_rankTwo_and_terminal
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.cycle_of_rankTwo_and_terminal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:42:47.620138+00:00
-- url     : https://prove2.me/theorems/dabb1e08-8ea2-5e06-b33d-ee1cc84fd29e
-- title:
--   Top Flag Subdivision: cycle of rank Two and terminal
-- statement:
--   If the two finite local cancellation theorems are proved, the concrete chain is an
--   unconditional simplicial cycle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L181-L186
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L181-L186

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.cycle_of_rankTwo_and_terminal
    (hrank : RankTwoCancellationTheorem)
    (hterminal : TerminalMultiplicityTheorem) :
    ∀ {p : Nat} (hp : Nat.Prime p), boundary hp = 0 := by sorry
