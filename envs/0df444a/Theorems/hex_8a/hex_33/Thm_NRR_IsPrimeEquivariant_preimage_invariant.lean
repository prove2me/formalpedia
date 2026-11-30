-- Prove2me | Theorems.hex_8a.hex_33.Thm_NRR_IsPrimeEquivariant_preimage_invariant
-- name    : NRR.IsPrimeEquivariant.preimage_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:22:53.053911+00:00
-- url     : https://prove2.me/theorems/8a33fba5-8d1a-5553-bc0c-2ad076d740e7
-- title:
--   Is Prime Equivariant: preimage invariant
-- statement:
--   The Is Prime Equivariant construction uses the preimage invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L54-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L54-L64

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.IsPrimeEquivariant.preimage_invariant
    [MulAction (PrimeSymmetry hp) X]
    [MulAction (PrimeSymmetry hp) Y]
    {f : X → Y} {T : Set Y}
    (hf : IsPrimeEquivariant (hp := hp) f)
    (hT : IsPrimeInvariant (hp := hp) T) :
    IsPrimeInvariant (hp := hp) (f ⁻¹' T) := by sorry
