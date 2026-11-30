-- Prove2me | Theorems.hex_a4.hex_59.Thm_NRR_PrimeConfigurationModel_allChildrenZeroSet_invariant
-- name    : NRR.PrimeConfigurationModel.allChildrenZeroSet_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:27:37.844193+00:00
-- url     : https://prove2.me/theorems/a45918be-8a44-5ecb-9f9b-7f153131597e
-- title:
--   Prime Configuration Model: all Children Zero Set invariant
-- statement:
--   The Prime Configuration Model construction uses the all Children Zero Set invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L82-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L82-L93

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.allChildrenZeroSet_invariant
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    ∀ g : PrimeSymmetry hp,
      ∀ z ∈ M.allChildrenZeroSet hA φ,
        M.smulBodyPointInterval (K := K) (A := A) g z ∈
          M.allChildrenZeroSet hA φ := by sorry
