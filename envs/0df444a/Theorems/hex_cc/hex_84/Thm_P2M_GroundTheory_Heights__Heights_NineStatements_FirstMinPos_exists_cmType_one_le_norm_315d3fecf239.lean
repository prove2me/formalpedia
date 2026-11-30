-- Prove2me | Theorems.hex_cc.hex_84.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_cmType_one_le_norm_315d3fecf239
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_cmType_one_le_norm_315d3fecf239
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:07.659679+00:00
-- url     : https://prove2.me/theorems/cc8414a1-5e67-4bb2-9122-cea2c8e03e33
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists cm Type one le norm 315d3fecf239: P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists cm Type one le norm
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists cm Type one le norm 315d3fecf239 construction uses the P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists cm Type one le norm 315d3fecf239 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L18-L29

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_cmType_one_le_norm_315d3fecf239 (A : HermDatum Em Ψ N j) {x : Em} (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ τ, 1 ≤ ‖A.emb τ x‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FirstMinPos».«exists_cmType_one_le_norm» := P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_cmType_one_le_norm_315d3fecf239
