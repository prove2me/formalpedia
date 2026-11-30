-- Prove2me | Theorems.hex_57.hex_24.Thm_NRR_PrimeConfigurationModel_smul_eq_self_imp
-- name    : NRR.PrimeConfigurationModel.smul_eq_self_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:17.011559+00:00
-- url     : https://prove2.me/theorems/5724a99e-59cd-5d16-a012-37179a851204
-- title:
--   Prime Configuration Model: smul eq self imp
-- statement:
--   The Prime Configuration Model construction uses the smul eq self imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L49-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L49-L56

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Theorems.hex_1d.hex_6a.Thm_NRR_Config_smul_eq_self_imp

set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.PrimeConfigurationModel
variable {hp : Nat.Prime p}
attribute [instance] PrimeConfigurationModel.metricSpace
  PrimeConfigurationModel.compactSpace
  PrimeConfigurationModel.nonemptyPoint
  PrimeConfigurationModel.pointAction

theorem NRR.PrimeConfigurationModel.smul_eq_self_imp
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point)
    (h : g • x = x) : g = 1 := by sorry
