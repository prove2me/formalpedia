-- Prove2me | Theorems.hex_b3.hex_3d.Thm_NRR_IsPrimeEquivariant_id
-- name    : NRR.IsPrimeEquivariant.id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:23.473605+00:00
-- url     : https://prove2.me/theorems/b33d7dbe-b362-516a-b3da-1161d6195e91
-- title:
--   Is Prime Equivariant: id
-- statement:
--   The Is Prime Equivariant construction uses the id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L22-L26
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L22-L26

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.IsPrimeEquivariant.id
    [MulAction (PrimeSymmetry hp) X] :
    IsPrimeEquivariant (hp := hp) (fun x : X => x) := by sorry
