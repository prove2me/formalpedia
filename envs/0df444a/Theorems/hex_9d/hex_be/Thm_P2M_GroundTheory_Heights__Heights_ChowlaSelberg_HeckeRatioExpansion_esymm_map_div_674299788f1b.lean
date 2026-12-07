-- Prove2me | Theorems.hex_9d.hex_be.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_map_div_674299788f1b
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_map_div_674299788f1b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:26.477718+00:00
-- url     : https://prove2.me/theorems/9dbed958-5494-57c3-9b2e-0d98ae686b8b
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm map div 674299788f1b: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm map div 674299788f1b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm map div 674299788f1b construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm map div 674299788f1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioExpansion.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioExpansion.lean#L24-L29

import Mathlib
import Definitions.hex_2a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioExpansion
import Definitions.hex_2d.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_IntSeriesRing
import Definitions.hex_4d.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_IntSeriesInv
import Definitions.hex_f0.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_DeltaIntSeries
import Definitions.hex_53.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_IntSeriesNorm
import Definitions.hex_b5.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioHolo
import Definitions.hex_a2.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioExpansion
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open UpperHalfPlane ModularForm PowerSeries Complex
open scoped Real Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_map_div_674299788f1b (s : Multiset ℂ) (d : ℂ) (k : ℕ) :
    (s.map (· / d)).esymm k = s.esymm k / d ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioExpansion».«esymm_map_div» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_map_div_674299788f1b
