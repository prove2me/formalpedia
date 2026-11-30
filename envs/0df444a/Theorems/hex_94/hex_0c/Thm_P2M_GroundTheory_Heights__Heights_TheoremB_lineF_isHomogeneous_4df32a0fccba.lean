-- Prove2me | Theorems.hex_94.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_lineF_isHomogeneous_4df32a0fccba
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_lineF_isHomogeneous_4df32a0fccba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:23.357137+00:00
-- url     : https://prove2.me/theorems/940cae4f-836b-5f42-a53e-cc110c91e49e
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B line F is Homogeneous 4df32a0fccba: P2 M Ground Theory Heights  Heights Theorem B line F is Homogeneous 4df32a0fccba
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B line F is Homogeneous 4df32a0fccba construction uses the P2 M Ground Theory Heights  Heights Theorem B line F is Homogeneous 4df32a0fccba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/LineFIsHomogeneous.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/LineFIsHomogeneous.lean#L13-L20

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_99.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsHomDecomp
import Definitions.hex_78.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_RecordEigenInputs
import Definitions.hex_09.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_LineFIsHomogeneous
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_lineF_isHomogeneous_4df32a0fccba {d : IndexData} (u : Idx d → ℚ) :
    (lineF d u).IsHomogeneous (d.D + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«lineF_isHomogeneous» := P2M_GroundTheory_Heights__Heights_TheoremB_lineF_isHomogeneous_4df32a0fccba
