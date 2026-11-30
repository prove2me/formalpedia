-- Prove2me | Theorems.hex_d2.hex_02.Thm_NRR_PrimeConfigurationModel_toConfig_smul
-- name    : NRR.PrimeConfigurationModel.toConfig_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:57.406739+00:00
-- url     : https://prove2.me/theorems/d20295f5-09a2-59d6-9c49-8bd416c6be59
-- title:
--   Prime Configuration Model: to Config smul
-- statement:
--   The Prime Configuration Model construction uses the to Config smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L37-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L37-L41

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.PrimeConfigurationModel
variable {hp : Nat.Prime p}
attribute [instance] PrimeConfigurationModel.metricSpace
  PrimeConfigurationModel.compactSpace
  PrimeConfigurationModel.nonemptyPoint
  PrimeConfigurationModel.pointAction

theorem NRR.PrimeConfigurationModel.toConfig_smul
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point) :
    M.toConfig (g • x) = g • M.toConfig x := by sorry
