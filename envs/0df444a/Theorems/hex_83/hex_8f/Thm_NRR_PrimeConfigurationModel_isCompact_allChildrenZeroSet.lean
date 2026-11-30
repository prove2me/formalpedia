-- Prove2me | Theorems.hex_83.hex_8f.Thm_NRR_PrimeConfigurationModel_isCompact_allChildrenZeroSet
-- name    : NRR.PrimeConfigurationModel.isCompact_allChildrenZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:19:26.84529+00:00
-- url     : https://prove2.me/theorems/838f2300-79cc-5293-b252-284fc208ecb1
-- title:
--   Prime Configuration Model: is Compact all Children Zero Set
-- statement:
--   The simultaneous zero locus in the total configuration cylinder is compact.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L50-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L50-L55

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.isCompact_allChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    IsCompact (M.allChildrenZeroSet hA φ) := by sorry
