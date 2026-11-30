-- Prove2me | Theorems.hex_87.hex_4a.Thm_NRR_PrimeConfigurationModel_not_mem_projectedAllChildrenZeroSet_right
-- name    : NRR.PrimeConfigurationModel.not_mem_projectedAllChildrenZeroSet_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:15:56.356132+00:00
-- url     : https://prove2.me/theorems/874a0af9-66ab-5fce-8510-cf85ef1709bd
-- title:
--   Prime Configuration Model: not mem projected All Children Zero Set right
-- statement:
--   No projected simultaneous zero occurs at the upper endpoint.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L103-L114
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L103-L114

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.not_mem_projectedAllChildrenZeroSet_right
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (C : BodySpace K A) :
    (C, SignedInterval.right) ∉ M.projectedAllChildrenZeroSet hA φ := by sorry
