-- Prove2me | Theorems.hex_bf.hex_24.Thm_NRR_EMP_VariableBody_siteRadius_nonneg
-- name    : NRR.EMP.VariableBody.siteRadius_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:47:41.780128+00:00
-- url     : https://prove2.me/theorems/bf24b8b7-641c-5f29-beb3-67cc81a25b70
-- title:
--   Variable Body: site Radius nonneg
-- statement:
--   The Variable Body construction uses the site Radius nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L99-L100
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L99-L100

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem NRR.EMP.VariableBody.siteRadius_nonneg (sites : SiteFamily X n) : 0 ≤ siteRadius sites := by sorry
