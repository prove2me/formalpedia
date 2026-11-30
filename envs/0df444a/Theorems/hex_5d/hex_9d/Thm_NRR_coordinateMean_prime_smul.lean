-- Prove2me | Theorems.hex_5d.hex_9d.Thm_NRR_coordinateMean_prime_smul
-- name    : NRR.coordinateMean_prime_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:02.927056+00:00
-- url     : https://prove2.me/theorems/5d9d5937-a5e1-5e25-beee-961db241f1bd
-- title:
--   NRR: coordinate Mean prime smul
-- statement:
--   The NRR construction uses the coordinate Mean prime smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L70-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/FixedVectors.lean#L70-L73

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
set_option autoImplicit true
open NRR
variable {p : ℕ}

theorem NRR.coordinateMean_prime_smul
    (hp : Nat.Prime p) (v : Fin p → ℝ) (g : PrimeSymmetry hp) :
    coordinateMean hp.pos (g • v) = coordinateMean hp.pos v := by sorry
