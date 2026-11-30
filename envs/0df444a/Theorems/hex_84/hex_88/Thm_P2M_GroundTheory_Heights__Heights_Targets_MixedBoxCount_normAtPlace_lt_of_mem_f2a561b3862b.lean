-- Prove2me | Theorems.hex_84.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_normAtPlace_lt_of_mem_f2a561b3862b
-- name    : P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_normAtPlace_lt_of_mem_f2a561b3862b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:48.024359+00:00
-- url     : https://prove2.me/theorems/848891e5-c110-5964-ad0c-fd0967f826aa
-- title:
--   P2 M Ground Theory Heights  Heights Targets Mixed Box Count norm At Place lt of mem f2a561b3862b: P2 M Ground Theory Heights  Heights Targets Mixed Box Count norm At Place lt of mem f2a561b3862b
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Mixed Box Count norm At Place lt of mem f2a561b3862b construction uses the P2 M Ground Theory Heights  Heights Targets Mixed Box Count norm At Place lt of mem f2a561b3862b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PMixedBoxCount.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PMixedBoxCount.lean#L32-L40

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

theorem P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_normAtPlace_lt_of_mem_f2a561b3862b (F : Type) [Field F] [NumberField F] (g : InfinitePlace F → ℝ≥0)
    {x : mixedSpace F} (hx : x ∈ convexBodyLT F g) (w : InfinitePlace F) : normAtPlace w x < g w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«MixedBoxCount».«normAtPlace_lt_of_mem» := P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_normAtPlace_lt_of_mem_f2a561b3862b
