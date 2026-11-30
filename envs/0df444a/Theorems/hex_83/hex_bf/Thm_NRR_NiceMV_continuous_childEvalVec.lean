-- Prove2me | Theorems.hex_83.hex_bf.Thm_NRR_NiceMV_continuous_childEvalVec
-- name    : NRR.NiceMV.continuous_childEvalVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:55:41.544136+00:00
-- url     : https://prove2.me/theorems/83bfad4e-65ad-578b-8fed-0b5061e83080
-- title:
--   Nice MV: continuous child Eval Vec
-- statement:
--   **Continuity of the child evaluation vector.** The whole finite family of coordinate
--   evaluations depends continuously on the parameter, by `continuous_pi`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L63-L66
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L63-L66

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

theorem NRR.NiceMV.continuous_childEvalVec :
    Continuous fun z : (BodySpace K A × X) × SignedInterval =>
      fun i : Fin n => φ.childEval sites hA hn z i := by sorry
