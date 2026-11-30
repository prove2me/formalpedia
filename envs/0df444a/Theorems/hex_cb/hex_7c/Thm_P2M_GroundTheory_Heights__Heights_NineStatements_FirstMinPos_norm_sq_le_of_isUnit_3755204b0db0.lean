-- Prove2me | Theorems.hex_cb.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_norm_sq_le_of_isUnit_3755204b0db0
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_norm_sq_le_of_isUnit_3755204b0db0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:44:12.75877+00:00
-- url     : https://prove2.me/theorems/cb7c93e9-5e55-58ee-8af1-421f40b7eb71
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements First Min Pos norm sq le of is Unit 3755204b0db0: P2 M Ground Theory Heights  Heights Nine Statements First Min Pos norm sq le of is Unit 3755204b0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements First Min Pos norm sq le of is Unit 3755204b0db0 construction uses the P2 M Ground Theory Heights  Heights Nine Statements First Min Pos norm sq le of is Unit 3755204b0db0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L69-L79

import Mathlib
import Definitions.hex_6e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsMeanLogPlus
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_norm_sq_le_of_isUnit_3755204b0db0 {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P.det) (w : Fin N → ℂ) (b : Fin N) :
    ‖w b‖ ^ 2 ≤ (∑ a, ‖P b a‖ ^ 2) * ∑ a, ‖(P⁻¹ *ᵥ w) a‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FirstMinPos».«norm_sq_le_of_isUnit» := P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_norm_sq_le_of_isUnit_3755204b0db0
