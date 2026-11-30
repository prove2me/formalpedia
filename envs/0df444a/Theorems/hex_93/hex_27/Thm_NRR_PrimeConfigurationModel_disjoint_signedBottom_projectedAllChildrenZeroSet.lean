-- Prove2me | Theorems.hex_93.hex_27.Thm_NRR_PrimeConfigurationModel_disjoint_signedBottom_projectedAllChildrenZeroSet
-- name    : NRR.PrimeConfigurationModel.disjoint_signedBottom_projectedAllChildrenZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:46.538727+00:00
-- url     : https://prove2.me/theorems/9327f075-8e5d-5089-bc47-b0a78e70a18b
-- title:
--   Prime Configuration Model: disjoint signed Bottom projected All Children Zero Set
-- statement:
--   The bottom boundary is disjoint from the projected simultaneous-zero set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L117-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L117-L127

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.disjoint_signedBottom_projectedAllChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Disjoint (signedBottom (BodySpace K A))
      (M.projectedAllChildrenZeroSet hA φ) := by sorry
