-- Prove2me | Theorems.hex_8a.hex_65.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_linearCombination_injective_7540cd8c4aef
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_linearCombination_injective_7540cd8c4aef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:47.527387+00:00
-- url     : https://prove2.me/theorems/8a6540fc-9721-53aa-8e72-63bad686123c
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements linear Combination injective 7540cd8c4aef: P2 M Ground Theory Heights  Heights Nine Statements linear Combination injective 7540cd8c4aef
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements linear Combination injective 7540cd8c4aef construction uses the P2 M Ground Theory Heights  Heights Nine Statements linear Combination injective 7540cd8c4aef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L19-L25

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {F : Type} [Field F] [NumberField F] {N ρ : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_linearCombination_injective_7540cd8c4aef {w : Fin ρ → Fin N → F} (hw : LinearIndependent F w) :
    Function.Injective (Fintype.linearCombination (𝓞 F) w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«linearCombination_injective» := P2M_GroundTheory_Heights__Heights_NineStatements_linearCombination_injective_7540cd8c4aef
