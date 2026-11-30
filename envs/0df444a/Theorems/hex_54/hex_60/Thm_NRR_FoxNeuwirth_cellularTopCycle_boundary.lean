-- Prove2me | Theorems.hex_54.hex_60.Thm_NRR_FoxNeuwirth_cellularTopCycle_boundary
-- name    : NRR.FoxNeuwirth.cellularTopCycle_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:29:43.313064+00:00
-- url     : https://prove2.me/theorems/5460e27e-b2be-5c31-a44e-096d457f1fbc
-- title:
--   Fox Neuwirth: cellular Top Cycle boundary
-- statement:
--   The Fox Neuwirth construction uses the cellular Top Cycle boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L53-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L53-L57

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.cellularTopCycle_boundary
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (s : ProperSplit p) :
    (cellularTopCycle hp).boundaryCoefficient a s = 0 := by sorry
