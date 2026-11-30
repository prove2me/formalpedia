-- Prove2me | Theorems.hex_51.hex_55.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_top_697031de73c8
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_top_697031de73c8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:44.564377+00:00
-- url     : https://prove2.me/theorems/5155dedb-14ea-59e3-bdf8-311b70ac8fbd
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements ideal Lat top 697031de73c8: P2 M Ground Theory Heights  Heights Nine Statements ideal Lat top 697031de73c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements ideal Lat top 697031de73c8 construction uses the P2 M Ground Theory Heights  Heights Nine Statements ideal Lat top 697031de73c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L64-L66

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
omit [NumberField F]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_top_697031de73c8 (w : Fin ρ → Fin N → F) :
    idealLat w ⊤ = Submodule.span (𝓞 F) (Set.range w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«idealLat_top» := P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_top_697031de73c8
