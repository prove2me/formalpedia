-- Prove2me | Theorems.hex_6c.hex_07.Thm_NRR_PrimeSymmetry_coordinate_fixed_constant
-- name    : NRR.PrimeSymmetry.coordinate_fixed_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:43.269631+00:00
-- url     : https://prove2.me/theorems/6c078f0f-3469-5f87-bb2c-7badea7b4161
-- title:
--   Prime Symmetry: coordinate fixed constant
-- statement:
--   The Prime Symmetry construction uses the coordinate fixed constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L14-L24
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L14-L24

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
set_option autoImplicit true
open NRR
variable {p : ℕ}

theorem NRR.PrimeSymmetry.coordinate_fixed_constant
    (hp : Nat.Prime p) (v : Fin p → ℝ)
    (hfix : ∀ g : PrimeSymmetry hp, g • v = v) :
    ∀ i j, v i = v j := by sorry
