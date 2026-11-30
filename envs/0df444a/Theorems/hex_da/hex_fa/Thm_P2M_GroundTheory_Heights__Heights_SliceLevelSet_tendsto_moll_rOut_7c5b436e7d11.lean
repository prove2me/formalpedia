-- Prove2me | Theorems.hex_da.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_tendsto_moll_rOut_7c5b436e7d11
-- name    : P2M_GroundTheory_Heights__Heights_SliceLevelSet_tendsto_moll_rOut_7c5b436e7d11
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:16.938246+00:00
-- url     : https://prove2.me/theorems/dafa619c-717f-519e-8e13-2484763b722c
-- title:
--   P2 M Ground Theory Heights  Heights Slice Level Set tendsto moll r Out 7c5b436e7d11: P2 M Ground Theory Heights  Heights Slice Level Set tendsto moll r Out 7c5b436e7d11
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Level Set tendsto moll r Out 7c5b436e7d11 construction uses the P2 M Ground Theory Heights  Heights Slice Level Set tendsto moll r Out 7c5b436e7d11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L22-L25

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSet

theorem P2M_GroundTheory_Heights__Heights_SliceLevelSet_tendsto_moll_rOut_7c5b436e7d11 : Tendsto (fun k => (moll k).rOut) atTop (𝓝 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLevelSet».«tendsto_moll_rOut» := P2M_GroundTheory_Heights__Heights_SliceLevelSet_tendsto_moll_rOut_7c5b436e7d11
