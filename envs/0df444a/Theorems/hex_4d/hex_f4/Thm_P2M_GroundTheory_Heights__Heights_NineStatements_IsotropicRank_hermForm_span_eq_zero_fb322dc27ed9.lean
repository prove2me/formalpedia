-- Prove2me | Theorems.hex_4d.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_hermForm_span_eq_zero_fb322dc27ed9
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_hermForm_span_eq_zero_fb322dc27ed9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:56.170985+00:00
-- url     : https://prove2.me/theorems/4df480ad-ac4a-5aa2-aea0-e4d9c78ee080
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank herm Form span eq zero fb322dc27ed9: P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank herm Form span eq zero fb322d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank herm Form span eq zero fb322dc27ed9 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank herm Form span eq zero fb322dc27ed9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PIsotropicRank.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PIsotropicRank.lean#L15-L30

import Mathlib
import Definitions.hex_34.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Definitions.hex_8f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PIsotropicRank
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
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank

theorem P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_hermForm_span_eq_zero_fb322dc27ed9 {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) Em) (S : Set (Fin N → Em)) (hS : ∀ v ∈ S, ∀ w ∈ S, hermForm Em H v w = 0) :
    ∀ x ∈ Submodule.span Em S, ∀ y ∈ Submodule.span Em S, hermForm Em H x y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«IsotropicRank».«hermForm_span_eq_zero» := P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_hermForm_span_eq_zero_fb322dc27ed9
