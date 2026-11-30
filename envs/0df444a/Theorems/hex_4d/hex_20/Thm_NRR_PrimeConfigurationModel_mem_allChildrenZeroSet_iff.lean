-- Prove2me | Theorems.hex_4d.hex_20.Thm_NRR_PrimeConfigurationModel_mem_allChildrenZeroSet_iff
-- name    : NRR.PrimeConfigurationModel.mem_allChildrenZeroSet_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:16:08.984905+00:00
-- url     : https://prove2.me/theorems/4d20cd22-aa99-5ded-8421-e72aa2e158a8
-- title:
--   Prime Configuration Model: mem all Children Zero Set iff
-- statement:
--   The Prime Configuration Model construction uses the mem all Children Zero Set iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L57-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L57-L73

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Theorems.hex_c3.hex_9d.Thm_NRR_NiceMV_mem_allChildrenZeroSet_iff

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.mem_allChildrenZeroSet_iff
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (z : (BodySpace K A × M.Point) × SignedInterval) :
    z ∈ M.allChildrenZeroSet hA φ ↔
      ∀ i : Fin p,
        φ.Zero (EMP.VariableBody.child M.sites hA hp.pos z.1 i) z.2 := by sorry
