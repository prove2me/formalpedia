-- Prove2me | Theorems.hex_94.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_regularAt_of_isUnitOn_c8ee8e34b3bf
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_regularAt_of_isUnitOn_c8ee8e34b3bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:46.362282+00:00
-- url     : https://prove2.me/theorems/941c17b0-8838-5cbe-93f1-070a1b286389
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local regular At of is Unit On c8ee8e34b3bf: P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local regular At of is
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local regular At of is Unit On c8ee8e34b3bf construction uses the P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local regular At of is Unit On c8ee8e34b3bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GramAtLocalLog.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GramAtLocalLog.lean#L33-L54

import Mathlib
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_12.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_SplitModelToPlaceModel
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_d9.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramAtLocalLog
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.MuFrameNormLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_regularAt_of_isUnitOn_c8ee8e34b3bf {y : (Σ k, ι k) → Ω} {c : (k : K) → ι k} {f u : Ω}
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) (hd : InFrameDomain y c f z)
    (hu : IsUnitOn y c f u) :
    IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y u z ∧ IndefiniteRowSideFullHecke.LowerBoundFree.valAt y u z ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MuFrameNormLocal».«regularAt_of_isUnitOn» := P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_regularAt_of_isUnitOn_c8ee8e34b3bf
