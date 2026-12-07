-- Prove2me | Theorems.hex_70.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_map_div_b88b551eadd5
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_map_div_b88b551eadd5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:46.29407+00:00
-- url     : https://prove2.me/theorems/70ff0581-b7cf-5d05-9957-59c9f052c6fe
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm map div b88b551eadd5: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm map div b88b551e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm map div b88b551eadd5 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm map div b88b551eadd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L30-L35

import Mathlib
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
import Definitions.hex_6f.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoleOrders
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
open UpperHalfPlane Filter Topology Complex
open scoped Real
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_map_div_b88b551eadd5 (s : Multiset ℂ) (d : ℂ) (k : ℕ) :
    (s.map (· / d)).esymm k = s.esymm k / d ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioPoleOrders».«esymm_map_div» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_map_div_b88b551eadd5
