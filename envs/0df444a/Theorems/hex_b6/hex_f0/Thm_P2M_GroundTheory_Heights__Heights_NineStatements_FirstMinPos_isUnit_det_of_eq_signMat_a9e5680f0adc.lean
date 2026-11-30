-- Prove2me | Theorems.hex_b6.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_isUnit_det_of_eq_signMat_a9e5680f0adc
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_isUnit_det_of_eq_signMat_a9e5680f0adc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:44:12.266139+00:00
-- url     : https://prove2.me/theorems/b6f0a3cc-fa26-546b-84de-90f866f3040c
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements First Min Pos is Unit det of eq sign Mat a9e5680f0adc: P2 M Ground Theory Heights  Heights Nine Statements First Min Pos is Unit det of eq sign Mat
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements First Min Pos is Unit det of eq sign Mat a9e5680f0adc construction uses the P2 M Ground Theory Heights  Heights Nine Statements First Min Pos is Unit det of eq sign Mat a9e5680f0adc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L58-L67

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_isUnit_det_of_eq_signMat_a9e5680f0adc {P A : Matrix (Fin N) (Fin N) ℂ} (h : Pᴴ * A * P = signMat N j) :
    IsUnit P.det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FirstMinPos».«isUnit_det_of_eq_signMat» := P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_isUnit_det_of_eq_signMat_a9e5680f0adc
