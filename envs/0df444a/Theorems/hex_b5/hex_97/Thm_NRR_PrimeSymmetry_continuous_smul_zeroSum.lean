-- Prove2me | Theorems.hex_b5.hex_97.Thm_NRR_PrimeSymmetry_continuous_smul_zeroSum
-- name    : NRR.PrimeSymmetry.continuous_smul_zeroSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:57.726948+00:00
-- url     : https://prove2.me/theorems/b5977e78-4948-5742-9cd2-96429c993750
-- title:
--   Prime Symmetry: continuous smul zero Sum
-- statement:
--   The Prime Symmetry construction uses the continuous smul zero Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L69-L71
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L69-L71

import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeSymmetry

theorem NRR.PrimeSymmetry.continuous_smul_zeroSum (g : PrimeSymmetry hp) :
    Continuous fun v : ZeroSum p => g • v := by sorry
