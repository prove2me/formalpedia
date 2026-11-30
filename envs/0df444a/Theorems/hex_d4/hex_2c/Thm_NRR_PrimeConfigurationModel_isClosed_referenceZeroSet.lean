-- Prove2me | Theorems.hex_d4.hex_2c.Thm_NRR_PrimeConfigurationModel_isClosed_referenceZeroSet
-- name    : NRR.PrimeConfigurationModel.isClosed_referenceZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:25:46.432314+00:00
-- url     : https://prove2.me/theorems/d42c0a54-e43e-588a-8e3b-2f7dfa6bddea
-- title:
--   Prime Configuration Model: is Closed reference Zero Set
-- statement:
--   The Prime Configuration Model construction uses the is Closed reference Zero Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L72-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L72-L74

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

theorem NRR.PrimeConfigurationModel.isClosed_referenceZeroSet (M : PrimeConfigurationModel hp) :
    IsClosed M.referenceZeroSet := by sorry
