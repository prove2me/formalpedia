-- Prove2me | Theorems.hex_cc.hex_c5.Thm_NRR_PrimeConfigurationModel_isClosed_projectedAllChildrenZeroSet
-- name    : NRR.PrimeConfigurationModel.isClosed_projectedAllChildrenZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:16:22.343704+00:00
-- url     : https://prove2.me/theorems/ccc589a3-b0c0-520f-b719-30c835042a5d
-- title:
--   Prime Configuration Model: is Closed projected All Children Zero Set
-- statement:
--   The projected simultaneous-zero set is closed.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L81-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L81-L86

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.isClosed_projectedAllChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    IsClosed (M.projectedAllChildrenZeroSet hA φ) := by sorry
