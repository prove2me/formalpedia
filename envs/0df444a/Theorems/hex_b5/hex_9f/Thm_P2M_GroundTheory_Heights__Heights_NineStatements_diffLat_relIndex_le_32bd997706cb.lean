-- Prove2me | Theorems.hex_b5.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_relIndex_le_32bd997706cb
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_relIndex_le_32bd997706cb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:37:28.682735+00:00
-- url     : https://prove2.me/theorems/b59f4a05-bddc-5f37-a3e1-c511cfd8f666
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements diff Lat rel Index le 32bd997706cb: P2 M Ground Theory Heights  Heights Nine Statements diff Lat rel Index le 32bd997706cb
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements diff Lat rel Index le 32bd997706cb construction uses the P2 M Ground Theory Heights  Heights Nine Statements diff Lat rel Index le 32bd997706cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L106-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L106-L150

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_relIndex_le_32bd997706cb (s : Em →+* K) {M' M : Submodule (𝓞 Em) (Fin N → Em)} (hle : M' ≤ M) (hfg : M.FG)
    (hM : M'.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0) :
    letI : Algebra Em K := s.toAlgebra
    (diffLat s M').toAddSubgroup.relIndex (diffLat s M).toAddSubgroup ≤
      M'.toAddSubgroup.relIndex M.toAddSubgroup ^ Module.finrank Em K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«diffLat_relIndex_le» := P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_relIndex_le_32bd997706cb
