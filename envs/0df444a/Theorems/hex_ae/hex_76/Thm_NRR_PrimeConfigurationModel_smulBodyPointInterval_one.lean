-- Prove2me | Theorems.hex_ae.hex_76.Thm_NRR_PrimeConfigurationModel_smulBodyPointInterval_one
-- name    : NRR.PrimeConfigurationModel.smulBodyPointInterval_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:12:50.831917+00:00
-- url     : https://prove2.me/theorems/ae768b15-9f41-5fa5-add3-0ca93e0a80f1
-- title:
--   Prime Configuration Model: smul Body Point Interval one
-- statement:
--   The Prime Configuration Model construction uses the smul Body Point Interval one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L58-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L58-L63

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.smulBodyPointInterval_one
    (M : PrimeConfigurationModel hp)
    (z : (BodySpace K A × M.Point) × SignedInterval) :
    M.smulBodyPointInterval (1 : PrimeSymmetry hp) z = z := by sorry
