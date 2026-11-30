-- Prove2me | Theorems.hex_4b.hex_42.Thm_NRR_PrimeConfigurationModel_allChildrenZeroSet_disjoint_right
-- name    : NRR.PrimeConfigurationModel.allChildrenZeroSet_disjoint_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:29:10.068407+00:00
-- url     : https://prove2.me/theorems/4b425bd2-bc64-55d5-aa03-2434a76030a0
-- title:
--   Prime Configuration Model: all Children Zero Set disjoint right
-- statement:
--   The Prime Configuration Model construction uses the all Children Zero Set disjoint right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L108-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L108-L119

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
variable {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.allChildrenZeroSet_disjoint_right
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Disjoint (M.allChildrenZeroSet hA φ) (M.rightBoundary K A) := by sorry
