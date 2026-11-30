-- Prove2me | Theorems.hex_c6.hex_f9.Thm_NRR_PrimeConfigurationModel_isCompact_projectedAllChildrenZeroSet
-- name    : NRR.PrimeConfigurationModel.isCompact_projectedAllChildrenZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:19:42.729852+00:00
-- url     : https://prove2.me/theorems/c6f97dc5-f58c-5bfe-be63-c360e02ee242
-- title:
--   Prime Configuration Model: is Compact projected All Children Zero Set
-- statement:
--   The projected simultaneous-zero set is compact.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L58-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L58-L78

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.isCompact_projectedAllChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    IsCompact (M.projectedAllChildrenZeroSet hA φ) := by sorry
