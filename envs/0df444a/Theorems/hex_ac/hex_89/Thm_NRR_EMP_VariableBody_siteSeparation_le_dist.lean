-- Prove2me | Theorems.hex_ac.hex_89.Thm_NRR_EMP_VariableBody_siteSeparation_le_dist
-- name    : NRR.EMP.VariableBody.siteSeparation_le_dist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:50:30.74626+00:00
-- url     : https://prove2.me/theorems/ac89a6ec-8139-5a18-a5fd-c0ef2cd492dc
-- title:
--   Variable Body: site Separation le dist
-- statement:
--   The Variable Body construction uses the site Separation le dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L118-L121
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L118-L121

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem NRR.EMP.VariableBody.siteSeparation_le_dist
    (sites : SiteFamily X n) (x : X) {i j : Fin n} (hij : i ≠ j) :
    siteSeparation sites ≤ dist ((sites x).pts i) ((sites x).pts j) := by sorry
