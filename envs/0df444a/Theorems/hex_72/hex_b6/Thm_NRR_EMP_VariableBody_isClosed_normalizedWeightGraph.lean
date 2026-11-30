-- Prove2me | Theorems.hex_72.hex_b6.Thm_NRR_EMP_VariableBody_isClosed_normalizedWeightGraph
-- name    : NRR.EMP.VariableBody.isClosed_normalizedWeightGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:54.425814+00:00
-- url     : https://prove2.me/theorems/72b61317-93fe-5800-9286-7770f613d9f8
-- title:
--   Variable Body: is Closed normalized Weight Graph
-- statement:
--   **The normalized-weight graph is closed.** It is the preimage of the closed normalized
--   equal-area relation under the continuous reparameterization `((C, x), w) ↦ (C, sites x, w)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L98-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L98-L107

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.isClosed_normalizedWeightGraph
    {X : Type*} [TopologicalSpace X]
    (sites : C(X, Config n)) (hA : 0 < A) :
    IsClosed (NormalizedWeightGraph (K := K) (A := A) sites hA) := by sorry
