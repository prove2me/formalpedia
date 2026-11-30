-- Prove2me | Theorems.hex_49.hex_a2.Thm_NRR_PrimeSymmetry_coordinate_fixed_iff_constant
-- name    : NRR.PrimeSymmetry.coordinate_fixed_iff_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:22:49.571555+00:00
-- url     : https://prove2.me/theorems/49a2ddac-8a6a-54bf-9503-80ffb38cf6bb
-- title:
--   Prime Symmetry: coordinate fixed iff constant
-- statement:
--   The Prime Symmetry construction uses the coordinate fixed iff constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L26-L38
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L26-L38

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
set_option autoImplicit true
open NRR
variable {p : ℕ}

theorem NRR.PrimeSymmetry.coordinate_fixed_iff_constant
    (hp : Nat.Prime p) (v : Fin p → ℝ) :
    (∀ g : PrimeSymmetry hp, g • v = v) ↔
      ∃ c : ℝ, v = fun _ => c := by sorry
