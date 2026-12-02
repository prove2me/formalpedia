-- Prove2me | Theorems.hex_73.hex_85.Thm_P2M_GroundTheory_LocalField_extendScalars_restrictScalars__981e08748a96
-- name    : P2M_GroundTheory_LocalField_extendScalars_restrictScalars__981e08748a96
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:24:05.250195+00:00
-- url     : https://prove2.me/theorems/7385741f-79eb-5418-82f1-a61451f61bc0
-- title:
--   P2 M Ground Theory Local Field extend Scalars restrict Scalars  981e08748a96: P2 M Ground Theory Local Field extend Scalars restrict Scalars  981e08748a96
-- statement:
--   The P2 M Ground Theory Local Field extend Scalars restrict Scalars  981e08748a96 construction uses the P2 M Ground Theory Local Field extend Scalars restrict Scalars  981e08748a96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L154-L157

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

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
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel Ω]
  [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  [FiniteDimensional K E]

theorem P2M_GroundTheory_LocalField_extendScalars_restrictScalars__981e08748a96 (L : IntermediateField E Ω) :
    IntermediateField.extendScalars (le_restrictScalars E L) = L := by sorry

alias «GroundTheory».«LocalField».«extendScalars_restrictScalars'» := P2M_GroundTheory_LocalField_extendScalars_restrictScalars__981e08748a96
