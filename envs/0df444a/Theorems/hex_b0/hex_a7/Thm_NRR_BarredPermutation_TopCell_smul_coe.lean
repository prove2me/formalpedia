-- Prove2me | Theorems.hex_b0.hex_a7.Thm_NRR_BarredPermutation_TopCell_smul_coe
-- name    : NRR.BarredPermutation.TopCell.smul_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:17:23.590679+00:00
-- url     : https://prove2.me/theorems/b0a71a79-fdd5-5d6f-bbb9-5b28fa09f112
-- title:
--   Top Cell: smul coe
-- statement:
--   The Top Cell construction uses the smul coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopCells.lean#L72-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopCells.lean#L72-L75

import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
import Definitions.hex_1c.hex_c5.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCells
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
open NRR.BarredPermutation.TopCell

theorem NRR.BarredPermutation.TopCell.smul_coe
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (c : TopCell p) :
    (g • c : TopCell p).1 = g • c.1 := by sorry

attribute [defeq] NRR.BarredPermutation.TopCell.smul_coe
