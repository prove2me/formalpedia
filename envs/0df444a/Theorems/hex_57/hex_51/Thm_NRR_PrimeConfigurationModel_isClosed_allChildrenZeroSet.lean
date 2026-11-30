-- Prove2me | Theorems.hex_57.hex_51.Thm_NRR_PrimeConfigurationModel_isClosed_allChildrenZeroSet
-- name    : NRR.PrimeConfigurationModel.isClosed_allChildrenZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:17:35.472491+00:00
-- url     : https://prove2.me/theorems/5751b289-63cd-5915-acf2-e0a1c09602ad
-- title:
--   Prime Configuration Model: is Closed all Children Zero Set
-- statement:
--   The Prime Configuration Model construction uses the is Closed all Children Zero Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L75-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L75-L80

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Theorems.hex_12.hex_98.Thm_NRR_NiceMV_isClosed_allChildrenZeroSet

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.isClosed_allChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    IsClosed (M.allChildrenZeroSet hA φ) := by sorry
