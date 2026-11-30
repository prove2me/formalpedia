-- Prove2me | Theorems.hex_6e.hex_81.Thm_GroundTheory_PAdicHodge_fixingSubgroup_upperField
-- name    : GroundTheory.PAdicHodge.fixingSubgroup_upperField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:27:20.721145+00:00
-- url     : https://prove2.me/theorems/6e816377-e505-452c-a3c9-be539b02c4fe
-- title:
--   PAdic Hodge: fixing Subgroup upper Field
-- statement:
--   The PAdic Hodge construction uses the fixing Subgroup upper Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L163-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L163-L165

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
  (L : IntermediateField K Ω)
variable {K Ω L}
variable [IsGalois K Ω]

theorem GroundTheory.PAdicHodge.fixingSubgroup_upperField (hL : IsAPF K Ω L) (u : ℝ) :
    (upperField K Ω L u).fixingSubgroup = upperSupFixing K Ω L u := by sorry
