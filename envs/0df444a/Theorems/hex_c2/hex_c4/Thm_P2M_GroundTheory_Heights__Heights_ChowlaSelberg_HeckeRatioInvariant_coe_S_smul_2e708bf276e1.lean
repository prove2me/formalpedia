-- Prove2me | Theorems.hex_c2.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_coe_S_smul_2e708bf276e1
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_coe_S_smul_2e708bf276e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:31.245489+00:00
-- url     : https://prove2.me/theorems/c2c4e1d8-c722-5e53-b78c-b27a2406d49c
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant coe S smul 2e708bf276e1: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant coe S smul 2e708bf276e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant coe S smul 2e708bf276e1 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant coe S smul 2e708bf276e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L93-L94

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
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
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_coe_S_smul_2e708bf276e1 (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«coe_S_smul» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_coe_S_smul_2e708bf276e1
