-- Prove2me | Theorems.hex_8b.hex_97.Thm_GroundTheory_PAdicHodge_fixingSubgroup_le_upperSupFixing
-- name    : GroundTheory.PAdicHodge.fixingSubgroup_le_upperSupFixing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:25:13.60792+00:00
-- url     : https://prove2.me/theorems/8b97f194-593e-5032-8a5c-d90b5c2668ed
-- title:
--   PAdic Hodge: fixing Subgroup le upper Sup Fixing
-- statement:
--   The PAdic Hodge construction uses the fixing Subgroup le upper Sup Fixing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L130-L131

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

theorem GroundTheory.PAdicHodge.fixingSubgroup_le_upperSupFixing (u : ℝ) : L.fixingSubgroup ≤ upperSupFixing K Ω L u := by sorry
