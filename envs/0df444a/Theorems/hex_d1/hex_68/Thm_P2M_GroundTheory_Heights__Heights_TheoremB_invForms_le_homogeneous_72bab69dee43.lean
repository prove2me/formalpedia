-- Prove2me | Theorems.hex_d1.hex_68.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_invForms_le_homogeneous_72bab69dee43
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_invForms_le_homogeneous_72bab69dee43
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:40:22.132971+00:00
-- url     : https://prove2.me/theorems/d16867c3-e1d5-52c5-8189-5955058a5eae
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B inv Forms le homogeneous 72bab69dee43: P2 M Ground Theory Heights  Heights Theorem B inv Forms le homogeneous 72bab69dee43
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B inv Forms le homogeneous 72bab69dee43 construction uses the P2 M Ground Theory Heights  Heights Theorem B inv Forms le homogeneous 72bab69dee43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/Statements.lean#L413-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/Statements.lean#L413-L419

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_d9.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagBasic
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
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
open MvPolynomial Finset
variable (d : IndexData)

theorem P2M_GroundTheory_Heights__Heights_TheoremB_invForms_le_homogeneous_72bab69dee43 : invForms d ≤ homogeneousSubmodule (Idx d) ℝ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«invForms_le_homogeneous» := P2M_GroundTheory_Heights__Heights_TheoremB_invForms_le_homogeneous_72bab69dee43
