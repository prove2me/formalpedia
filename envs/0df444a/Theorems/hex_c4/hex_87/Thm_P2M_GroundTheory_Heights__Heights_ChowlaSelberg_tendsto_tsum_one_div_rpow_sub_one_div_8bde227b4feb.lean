-- Prove2me | Theorems.hex_c4.hex_87.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tendsto_tsum_one_div_rpow_sub_one_div_8bde227b4feb
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tendsto_tsum_one_div_rpow_sub_one_div_8bde227b4feb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:08.614731+00:00
-- url     : https://prove2.me/theorems/c4874cff-2be5-516b-9a1a-db2eb580f1ef
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg tendsto tsum one div rpow sub one div 8bde227b4feb: P2 M Ground Theory Heights  Heights Chowla Selberg tendsto tsum one div rpow sub one div 8bde227b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg tendsto tsum one div rpow sub one div 8bde227b4feb construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg tendsto tsum one div rpow sub one div 8bde227b4feb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PGammaZetaLimit.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PGammaZetaLimit.lean#L12-L31

import Mathlib
import Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
import Definitions.hex_fc.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PGammaZetaLimit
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
open Filter Topology
open scoped Real
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tendsto_tsum_one_div_rpow_sub_one_div_8bde227b4feb :
    Tendsto (fun w : ℝ ↦ (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ w)) - 1 / (w - 1)) (𝓝[>] 1)
      (𝓝 Real.eulerMascheroniConstant) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«tendsto_tsum_one_div_rpow_sub_one_div» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tendsto_tsum_one_div_rpow_sub_one_div_8bde227b4feb
