-- Prove2me | Theorems.hex_60.hex_27.Thm_NRR_IsPrimeEquivariant_const_zero
-- name    : NRR.IsPrimeEquivariant.const_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:22:51.461683+00:00
-- url     : https://prove2.me/theorems/602720ba-3f42-5a1e-8966-63db47fc69fb
-- title:
--   Is Prime Equivariant: const zero
-- statement:
--   The Is Prime Equivariant construction uses the const zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L40-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L40-L46

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.IsPrimeEquivariant.const_zero
    [MulAction (PrimeSymmetry hp) X]
    [Zero Y] [MulAction (PrimeSymmetry hp) Y]
    (hzero : ∀ g : PrimeSymmetry hp, g • (0 : Y) = 0) :
    IsPrimeEquivariant (hp := hp) (fun _ : X => (0 : Y)) := by sorry
