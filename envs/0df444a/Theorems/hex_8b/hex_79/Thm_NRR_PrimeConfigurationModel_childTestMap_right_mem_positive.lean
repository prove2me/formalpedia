-- Prove2me | Theorems.hex_8b.hex_79.Thm_NRR_PrimeConfigurationModel_childTestMap_right_mem_positive
-- name    : NRR.PrimeConfigurationModel.childTestMap_right_mem_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:23.718359+00:00
-- url     : https://prove2.me/theorems/8b79e7a1-dde6-5f9f-b334-c9c60c55bbe5
-- title:
--   Prime Configuration Model: child Test Map right mem positive
-- statement:
--   The Prime Configuration Model construction uses the child Test Map right mem positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L72-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L72-L79

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
variable {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.childTestMap_right_mem_positive
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (C : BodySpace K A) (x : M.Point) :
    M.childTestMap hA φ ((C, x), SignedInterval.right) ∈ positiveOrthant p := by sorry
