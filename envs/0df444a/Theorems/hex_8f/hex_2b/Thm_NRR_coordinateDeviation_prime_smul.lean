-- Prove2me | Theorems.hex_8f.hex_2b.Thm_NRR_coordinateDeviation_prime_smul
-- name    : NRR.coordinateDeviation_prime_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:54.653129+00:00
-- url     : https://prove2.me/theorems/8f2b2b02-7608-5e70-adf2-cdc952147b46
-- title:
--   NRR: coordinate Deviation prime smul
-- statement:
--   The NRR construction uses the coordinate Deviation prime smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L75-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L75-L78

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
set_option autoImplicit true
open NRR
variable {p : ℕ}

theorem NRR.coordinateDeviation_prime_smul
    (hp : Nat.Prime p) (v : Fin p → ℝ) (g : PrimeSymmetry hp) :
    coordinateDeviation hp.pos (g • v) = g • coordinateDeviation hp.pos v := by sorry
