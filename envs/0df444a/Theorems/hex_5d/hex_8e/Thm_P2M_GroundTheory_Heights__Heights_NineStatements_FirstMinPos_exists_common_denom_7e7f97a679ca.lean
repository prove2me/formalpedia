-- Prove2me | Theorems.hex_5d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_common_denom_7e7f97a679ca
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_common_denom_7e7f97a679ca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:44:21.484546+00:00
-- url     : https://prove2.me/theorems/5d8ea9f2-1adf-57e2-b301-5e2d75e1fdea
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists common denom 7e7f97a679ca: P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists common denom 7e7f97a679ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists common denom 7e7f97a679ca construction uses the P2 M Ground Theory Heights  Heights Nine Statements First Min Pos exists common denom 7e7f97a679ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L31-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L31-L56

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_common_denom_7e7f97a679ca (A : HermDatum Em Ψ N j) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ v ∈ A.L, ∀ b, IsIntegral ℤ (d • v b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FirstMinPos».«exists_common_denom» := P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_common_denom_7e7f97a679ca
