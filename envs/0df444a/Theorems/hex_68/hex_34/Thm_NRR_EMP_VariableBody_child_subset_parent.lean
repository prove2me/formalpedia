-- Prove2me | Theorems.hex_68.hex_34.Thm_NRR_EMP_VariableBody_child_subset_parent
-- name    : NRR.EMP.VariableBody.child_subset_parent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:15.161318+00:00
-- url     : https://prove2.me/theorems/68341485-c511-5da1-bbc5-42519f4955fb
-- title:
--   Variable Body: child subset parent
-- statement:
--   The Variable Body construction uses the child subset parent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L61-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L61-L64

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]

theorem NRR.EMP.VariableBody.child_subset_parent
    (z : BodySpace K A × X) (i : Fin n) :
    ((child sites hA hn z i).body : Set Plane) ⊆ (K : Set Plane) := by sorry
