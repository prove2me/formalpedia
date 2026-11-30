-- Prove2me | Theorems.hex_a6.hex_0f.Thm_NRR_PrimeConfigurationModel_disjoint_signedTop_projectedAllChildrenZeroSet
-- name    : NRR.PrimeConfigurationModel.disjoint_signedTop_projectedAllChildrenZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:47.291155+00:00
-- url     : https://prove2.me/theorems/a60f6913-7647-5101-a689-8ba83a005ea6
-- title:
--   Prime Configuration Model: disjoint signed Top projected All Children Zero Set
-- statement:
--   The top boundary is disjoint from the projected simultaneous-zero set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L130-L140
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L130-L140

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.disjoint_signedTop_projectedAllChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Disjoint (signedTop (BodySpace K A))
      (M.projectedAllChildrenZeroSet hA φ) := by sorry
