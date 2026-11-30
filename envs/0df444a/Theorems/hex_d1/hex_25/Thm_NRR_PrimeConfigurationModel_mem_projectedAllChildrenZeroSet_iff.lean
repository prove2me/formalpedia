-- Prove2me | Theorems.hex_d1.hex_25.Thm_NRR_PrimeConfigurationModel_mem_projectedAllChildrenZeroSet_iff
-- name    : NRR.PrimeConfigurationModel.mem_projectedAllChildrenZeroSet_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:16:33.968143+00:00
-- url     : https://prove2.me/theorems/d1259250-b5f1-5916-870b-32028f003632
-- title:
--   Prime Configuration Model: mem projected All Children Zero Set iff
-- statement:
--   Membership in the projected zero set is exactly the existence of one configuration for which
--   all canonical children are zeros at the common parameter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L34-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean#L34-L47

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.mem_projectedAllChildrenZeroSet_iff
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (z : BodySpace K A × SignedInterval) :
    z ∈ M.projectedAllChildrenZeroSet hA φ ↔
      ∃ x : M.Point,
        ∀ i : Fin p,
          φ.Zero (EMP.VariableBody.child M.sites hA hp.pos (z.1, x) i) z.2 := by sorry
