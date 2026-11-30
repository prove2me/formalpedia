-- Prove2me | Theorems.hex_b1.hex_a1.Thm_NRR_EMP_VariableBody_normalizedWeight_relabel
-- name    : NRR.EMP.VariableBody.normalizedWeight_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:18.335628+00:00
-- url     : https://prove2.me/theorems/b1a1a60d-ea79-51b5-bebe-32989a1134f2
-- title:
--   Variable Body: normalized Weight relabel
-- statement:
--   The Variable Body construction uses the normalized Weight relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildEquivariance.lean#L18-L25
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildEquivariance.lean#L18-L25

import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Theorems.hex_79.hex_ea.Thm_NRR_EMP_normalizedWeight_relabel

set_option autoImplicit true
open NRR
open Geometry
variable {n p : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.normalizedWeight_relabel
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n)
    (σ : Equiv.Perm (Fin n)) :
    EMP.VariableBody.normalizedWeight hA hn C (Config.relabel σ s) =
      fun i => EMP.VariableBody.normalizedWeight hA hn C s (σ.symm i) := by sorry
