-- Prove2me | Theorems.hex_d8.hex_71.Thm_NRR_PrimeConfigurationModel_childTestMap_smul
-- name    : NRR.PrimeConfigurationModel.childTestMap_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:51.596844+00:00
-- url     : https://prove2.me/theorems/d871def2-1a6e-5e2b-b2aa-d332846627da
-- title:
--   Prime Configuration Model: child Test Map smul
-- statement:
--   The Prime Configuration Model construction uses the child Test Map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L34-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L34-L47

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.childTestMap_smul
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (g : PrimeSymmetry hp)
    (z : (BodySpace K A × M.Point) × SignedInterval) :
    M.childTestMap hA φ
      (M.smulBodyPointInterval (K := K) (A := A) g z) =
      g • M.childTestMap hA φ z := by sorry
