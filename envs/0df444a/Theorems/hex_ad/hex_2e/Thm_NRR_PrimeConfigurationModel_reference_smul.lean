-- Prove2me | Theorems.hex_ad.hex_2e.Thm_NRR_PrimeConfigurationModel_reference_smul
-- name    : NRR.PrimeConfigurationModel.reference_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:57.511666+00:00
-- url     : https://prove2.me/theorems/ad2e38a6-5a25-5e13-81af-6710ac773f37
-- title:
--   Prime Configuration Model: reference smul
-- statement:
--   The Prime Configuration Model construction uses the reference smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L43-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L43-L47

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

theorem NRR.PrimeConfigurationModel.reference_smul
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point) :
    M.reference (g • x) = g • M.reference x := by sorry
