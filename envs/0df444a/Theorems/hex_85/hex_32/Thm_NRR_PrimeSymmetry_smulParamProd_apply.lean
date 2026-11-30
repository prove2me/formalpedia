-- Prove2me | Theorems.hex_85.hex_32.Thm_NRR_PrimeSymmetry_smulParamProd_apply
-- name    : NRR.PrimeSymmetry.smulParamProd_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:23.614689+00:00
-- url     : https://prove2.me/theorems/853227b9-e4f8-5f99-85b3-3c28c8576fc7
-- title:
--   Prime Symmetry: smul Param Prod apply
-- statement:
--   The Prime Symmetry construction uses the smul Param Prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L96-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L96-L99

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.PrimeSymmetry.smulParamProd_apply
    [MulAction (PrimeSymmetry hp) X]
    (g : PrimeSymmetry hp) (z : P × X) :
    PrimeSymmetry.smulParamProd (hp := hp) g z = (z.1, g • z.2) := by sorry

attribute [defeq] NRR.PrimeSymmetry.smulParamProd_apply
