-- Prove2me | Theorems.hex_d0.hex_f9.Thm_NRR_PrimeSymmetry_zeroSum_fixed_eq_zero
-- name    : NRR.PrimeSymmetry.zeroSum_fixed_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:22:50.049082+00:00
-- url     : https://prove2.me/theorems/d0f9dd1d-0265-5a15-992b-9553bab78610
-- title:
--   Prime Symmetry: zero Sum fixed eq zero
-- statement:
--   The Prime Symmetry construction uses the zero Sum fixed eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L40-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L40-L68

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
set_option autoImplicit true
open NRR
variable {p : ℕ}

theorem NRR.PrimeSymmetry.zeroSum_fixed_eq_zero
    (hp : Nat.Prime p) (v : ZeroSum p)
    (hfix : ∀ g : PrimeSymmetry hp, g • v = v) :
    v = 0 := by sorry
