-- Prove2me | Theorems.hex_c9.hex_c2.Thm_NRR_PrimeConfigurationModel_child_smul
-- name    : NRR.PrimeConfigurationModel.child_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:18.600665+00:00
-- url     : https://prove2.me/theorems/c9c23576-06b8-524d-9c55-405ce132e3bc
-- title:
--   Prime Configuration Model: child smul
-- statement:
--   The Prime Configuration Model construction uses the child smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildEquivariance.lean#L43-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildEquivariance.lean#L43-L62

import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
set_option autoImplicit true
open NRR
open Geometry
variable {n p : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable {hp : Nat.Prime p}

theorem NRR.PrimeConfigurationModel.child_smul
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A) (C : BodySpace K A)
    (g : PrimeSymmetry hp) (x : M.Point) (i : Fin p) :
    EMP.VariableBody.child M.sites hA hp.pos (C, g • x) i =
      EMP.VariableBody.child M.sites hA hp.pos (C, x)
        ((PrimeSymmetry.toPerm hp g).symm i) := by sorry
