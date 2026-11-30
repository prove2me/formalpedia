-- Prove2me | Theorems.hex_7a.hex_19.Thm_GroundTheory_LocalField_relDeg_fixingOpenSubgroup
-- name    : GroundTheory.LocalField.relDeg_fixingOpenSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:45.276134+00:00
-- url     : https://prove2.me/theorems/7a195986-d40a-574b-81b3-f157fd38dba8
-- title:
--   Local Field: rel Deg fixing Open Subgroup
-- statement:
--   The Local Field construction uses the rel Deg fixing Open Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L101-L110

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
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
variable (E : IntermediateField K Ω) [FiniteDimensional K E]

theorem GroundTheory.LocalField.relDeg_fixingOpenSubgroup
    (σ : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    (localClassFieldData K Ω).relDeg (fixingOpenSubgroup E) σ =
      unramifiedDegree E Ω (fixingSubgroupHomeomorph E σ) := by sorry
