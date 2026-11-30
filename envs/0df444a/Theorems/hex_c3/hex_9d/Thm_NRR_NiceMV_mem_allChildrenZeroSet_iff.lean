-- Prove2me | Theorems.hex_c3.hex_9d.Thm_NRR_NiceMV_mem_allChildrenZeroSet_iff
-- name    : NRR.NiceMV.mem_allChildrenZeroSet_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:55:34.025269+00:00
-- url     : https://prove2.me/theorems/c39dfcdc-ba91-5caa-b82d-eaf57d533e6a
-- title:
--   Nice MV: mem all Children Zero Set iff
-- statement:
--   **Membership in the simultaneous child-zero set** is exactly the vanishing of every child
--   evaluation coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L81-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L81-L85

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_89.hex_93.Def_NRR_Multivalued_ChildEvaluation
set_option autoImplicit true
open NRR.Geometry
open NRR
open NRR.NiceMV
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable (sites : EMP.VariableBody.SiteFamily X n)
variable (hA : 0 < A) (hn : 0 < n)
variable (φ : NiceMV (BodySpace K (A / (n : ℝ))))
omit [CompactSpace X]

theorem NRR.NiceMV.mem_allChildrenZeroSet_iff
    (z : (BodySpace K A × X) × SignedInterval) :
    z ∈ φ.allChildrenZeroSet sites hA hn ↔
      ∀ i, φ.childEval sites hA hn z i = 0 := by sorry
