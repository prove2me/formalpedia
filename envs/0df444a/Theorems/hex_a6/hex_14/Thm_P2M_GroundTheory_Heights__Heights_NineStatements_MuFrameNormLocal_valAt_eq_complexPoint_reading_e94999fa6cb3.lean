-- Prove2me | Theorems.hex_a6.hex_14.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_valAt_eq_complexPoint_reading_e94999fa6cb3
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_valAt_eq_complexPoint_reading_e94999fa6cb3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:24.912132+00:00
-- url     : https://prove2.me/theorems/a6141bc1-a07f-4dec-924a-b9ace2e19d04
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local val At eq complex Point reading e94999fa6cb3: P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local val At eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local val At eq complex Point reading e94999fa6cb3 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local val At eq complex Point reading e94999fa6cb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GramAtLocalLog.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GramAtLocalLog.lean#L21-L31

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_valAt_eq_complexPoint_reading_e94999fa6cb3 {y : (Σ k, ι k) → Ω} {s : Ω} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) :
    LowerBoundFree.valAt y s z = IndefiniteRowSideFullHecke.LowerBoundFree.valAt y s z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MuFrameNormLocal».«valAt_eq_complexPoint_reading» := P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_valAt_eq_complexPoint_reading_e94999fa6cb3
