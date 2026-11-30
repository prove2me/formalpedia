-- Prove2me | Theorems.hex_52.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_step_c33b40739fe3
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_step_c33b40739fe3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:37:26.561904+00:00
-- url     : https://prove2.me/theorems/527e79a7-0328-5412-bfb9-0bad1464591d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements diff Lat step c33b40739fe3: P2 M Ground Theory Heights  Heights Nine Statements diff Lat step c33b40739fe3
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements diff Lat step c33b40739fe3 construction uses the P2 M Ground Theory Heights  Heights Nine Statements diff Lat step c33b40739fe3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L45-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L45-L104

import Mathlib
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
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
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_step_c33b40739fe3 (s : Em →+* K) (P : Submodule (𝓞 Em) (Fin N → Em)) (x : Fin N → Em)
    (hP : P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup ≠ 0) :
    letI : Algebra Em K := s.toAlgebra
    (diffLat s P).toAddSubgroup.relIndex (diffLat s (P ⊔ Submodule.span (𝓞 Em) {x})).toAddSubgroup ≤
      P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup ^ Module.finrank Em K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«diffLat_step» := P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_step_c33b40739fe3
