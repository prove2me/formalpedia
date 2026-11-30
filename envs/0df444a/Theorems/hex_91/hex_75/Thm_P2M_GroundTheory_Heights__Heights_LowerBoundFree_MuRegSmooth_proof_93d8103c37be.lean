-- Prove2me | Theorems.hex_91.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_proof_93d8103c37be
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_proof_93d8103c37be
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:34.747134+00:00
-- url     : https://prove2.me/theorems/91753ce7-b41c-547a-a09f-b7d2fff7a5d2
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth proof 93d8103c37be: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth proof 93d8103c37be
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth proof 93d8103c37be construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth proof 93d8103c37be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L106-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L106-L157

import Mathlib
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_88.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjSmoothAlong
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Theorems.hex_0c.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_proof_7b99b1a66983
import Theorems.hex_59.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_proof_fca2b6edb28d
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_54.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_proof_bb0a75628da6
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open MuRegSmooth TopNPoly

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_proof_93d8103c37be (hE : HermExtend.Statement) (hP : ProjSmoothAlong.Statement)
    (hVS : VertFactorSmooth.Statement) (hV : VertFactorPos.Statement) : MuRegSmooth.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuRegSmooth».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_proof_93d8103c37be
