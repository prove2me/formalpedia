-- Prove2me | Theorems.hex_d3.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_finite_box_1c4ec5e84dc7
-- name    : P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_finite_box_1c4ec5e84dc7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:54.310341+00:00
-- url     : https://prove2.me/theorems/d3c0e7dd-fe06-5539-84e2-519a731c5faf
-- title:
--   P2 M Ground Theory Heights  Heights Targets Mixed Box Count finite box 1c4ec5e84dc7: P2 M Ground Theory Heights  Heights Targets Mixed Box Count finite box 1c4ec5e84dc7
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Mixed Box Count finite box 1c4ec5e84dc7 construction uses the P2 M Ground Theory Heights  Heights Targets Mixed Box Count finite box 1c4ec5e84dc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PMixedBoxCount.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PMixedBoxCount.lean#L15-L28

import Mathlib
import Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
import Definitions.hex_20.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeCountVolume
import Definitions.hex_98.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PMixedBoxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Metric
open scoped ENNReal NNReal
open GroundTheory.Heights₂.Heights.Targets.MixedBoxCount
open scoped Classical

theorem P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_finite_box_1c4ec5e84dc7 (F : Type) [Field F] [NumberField F] (La : Submodule ℤ (mixedSpace F))
    [DiscreteTopology La] (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    {y : mixedSpace F | y ∈ La ∧ ∀ w, normAtPlace w y ≤ f w}.Finite := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«MixedBoxCount».«finite_box» := P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_finite_box_1c4ec5e84dc7
