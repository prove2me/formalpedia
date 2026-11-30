-- Prove2me | Theorems.hex_b9.hex_70.Thm_NRR_PrimeConfigurationModel_action_free
-- name    : NRR.PrimeConfigurationModel.action_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:25:41.724686+00:00
-- url     : https://prove2.me/theorems/b9701fe9-7576-5789-8237-6b1548f03614
-- title:
--   Prime Configuration Model: action free
-- statement:
--   The Prime Configuration Model construction uses the action free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L58-L61
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L58-L61

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Theorems.hex_3f.hex_0e.Thm_NRR_Config_action_free

set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.PrimeConfigurationModel
variable {hp : Nat.Prime p}
attribute [instance] PrimeConfigurationModel.metricSpace
  PrimeConfigurationModel.compactSpace
  PrimeConfigurationModel.nonemptyPoint
  PrimeConfigurationModel.pointAction

theorem NRR.PrimeConfigurationModel.action_free (M : PrimeConfigurationModel hp) :
    ∀ {g : PrimeSymmetry hp} {x : M.Point}, g • x = x → g = 1 := by sorry
