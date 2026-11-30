-- Prove2me | Theorems.hex_a0.hex_10.Thm_NRR_PrimeSymmetry_smulParamProd_one
-- name    : NRR.PrimeSymmetry.smulParamProd_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:29.314623+00:00
-- url     : https://prove2.me/theorems/a0109b24-8637-577a-8423-ea7414ae4da4
-- title:
--   Prime Symmetry: smul Param Prod one
-- statement:
--   The Prime Symmetry construction uses the smul Param Prod one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L83-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L83-L86

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.PrimeSymmetry.smulParamProd_one
    [MulAction (PrimeSymmetry hp) X] (z : P × X) :
    PrimeSymmetry.smulParamProd (hp := hp) (1 : PrimeSymmetry hp) z = z := by sorry
