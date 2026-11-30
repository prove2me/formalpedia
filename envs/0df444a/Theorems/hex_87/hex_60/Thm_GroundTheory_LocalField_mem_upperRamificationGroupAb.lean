-- Prove2me | Theorems.hex_87.hex_60.Thm_GroundTheory_LocalField_mem_upperRamificationGroupAb
-- name    : GroundTheory.LocalField.mem_upperRamificationGroupAb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:36.620944+00:00
-- url     : https://prove2.me/theorems/87603936-9903-5d2e-8747-273a3f8a04db
-- title:
--   Local Field: mem upper Ramification Group Ab
-- statement:
--   The Local Field construction uses the mem upper Ramification Group Ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L100-L105

import Mathlib
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.mem_upperRamificationGroupAb {v : ℝ}
    {g : maximalAbelianExtension K Ω ≃ₐ[K] maximalAbelianExtension K Ω} :
    g ∈ upperRamificationGroupAb K Ω v ↔
      ∀ (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L],
        restrictAb L (le_maximalAbelianExtension L) g ∈ upperRamificationGroup K L v := by sorry
