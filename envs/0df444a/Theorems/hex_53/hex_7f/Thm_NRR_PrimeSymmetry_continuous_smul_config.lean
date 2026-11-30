-- Prove2me | Theorems.hex_53.hex_7f.Thm_NRR_PrimeSymmetry_continuous_smul_config
-- name    : NRR.PrimeSymmetry.continuous_smul_config
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:56.962054+00:00
-- url     : https://prove2.me/theorems/537fbf05-b1da-5528-a44d-6ff68e88fd78
-- title:
--   Prime Symmetry: continuous smul config
-- statement:
--   The Prime Symmetry construction uses the continuous smul config property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L65-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L65-L67

import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeSymmetry

theorem NRR.PrimeSymmetry.continuous_smul_config (g : PrimeSymmetry hp) :
    Continuous fun s : Config p => g • s := by sorry
