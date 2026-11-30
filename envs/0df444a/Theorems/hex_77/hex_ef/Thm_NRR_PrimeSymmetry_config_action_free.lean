-- Prove2me | Theorems.hex_77.hex_ef.Thm_NRR_PrimeSymmetry_config_action_free
-- name    : NRR.PrimeSymmetry.config_action_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:22:48.513643+00:00
-- url     : https://prove2.me/theorems/77ef2c83-ef0b-5a15-867e-ef59843ef02e
-- title:
--   Prime Symmetry: config action free
-- statement:
--   The Prime Symmetry construction uses the config action free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L79-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L79-L82

import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeSymmetry

theorem NRR.PrimeSymmetry.config_action_free :
    ∀ {g : PrimeSymmetry hp} {s : Config p}, g • s = s → g = 1 := by sorry
