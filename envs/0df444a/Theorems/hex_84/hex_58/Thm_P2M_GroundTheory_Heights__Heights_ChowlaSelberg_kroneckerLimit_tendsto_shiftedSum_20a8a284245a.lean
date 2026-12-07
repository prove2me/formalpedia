-- Prove2me | Theorems.hex_84.hex_58.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_shiftedSum_20a8a284245a
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_shiftedSum_20a8a284245a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:06.489794+00:00
-- url     : https://prove2.me/theorems/84581daa-741d-55ac-a4b7-682ca372de22
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto shifted Sum 20a8a284245a: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto shifted Sum 20a8a284245a
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto shifted Sum 20a8a284245a construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto shifted Sum 20a8a284245a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L28-L42

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
import Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
import Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
import Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
import Definitions.hex_06.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open Filter Topology Set
open scoped Real UpperHalfPlane ModularForm
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_shiftedSum_20a8a284245a (hT : ShiftedSumIntegral.Statement) {a : ℝ} (ha : 0 < a)
    (u : ℝ) :
    Tendsto (fun s : ℝ ↦ ∑' n : ℤ, (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-s)) (𝓝[>] 1)
      (𝓝 (∑' n : ℤ, (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-1 : ℝ))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerLimit_tendsto_shiftedSum» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_shiftedSum_20a8a284245a
