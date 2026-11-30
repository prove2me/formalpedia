-- Prove2me | Theorems.hex_a3.hex_33.Thm_GroundTheory_Arith_SchemeCoh_epi_toSheaf_map
-- name    : GroundTheory.Arith.SchemeCoh.epi_toSheaf_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:55:48.402234+00:00
-- url     : https://prove2.me/theorems/a333433d-682e-5f44-8e0b-d82abe002c3b
-- title:
--   Scheme Coh: epi to Sheaf map
-- statement:
--   The Scheme Coh construction uses the epi to Sheaf map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ModulesAbExact.lean#L15-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ModulesAbExact.lean#L15-L51

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.epi_toSheaf_map {M N : SheafOfModules.{u} X.ringCatSheaf} (φ : M ⟶ N) [Epi φ] :
    Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) := by sorry
