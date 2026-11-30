-- Prove2me | Theorems.hex_c3.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_relIndex_mul_ideal_fddb6054fc2b
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_relIndex_mul_ideal_fddb6054fc2b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:37:28.409133+00:00
-- url     : https://prove2.me/theorems/c32fa572-b6c1-5a3e-984a-93851548b42e
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements rel Index mul ideal fddb6054fc2b: P2 M Ground Theory Heights  Heights Nine Statements rel Index mul ideal fddb6054fc2b
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements rel Index mul ideal fddb6054fc2b construction uses the P2 M Ground Theory Heights  Heights Nine Statements rel Index mul ideal fddb6054fc2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L38-L43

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_relIndex_mul_ideal_fddb6054fc2b {F : Type} [Field F] [NumberField F] (D B : Ideal (𝓞 F)) (hD : Ideal.absNorm D ≠ 0) :
    (D * B).toAddSubgroup.relIndex D.toAddSubgroup = Ideal.absNorm B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«relIndex_mul_ideal» := P2M_GroundTheory_Heights__Heights_NineStatements_relIndex_mul_ideal_fddb6054fc2b
