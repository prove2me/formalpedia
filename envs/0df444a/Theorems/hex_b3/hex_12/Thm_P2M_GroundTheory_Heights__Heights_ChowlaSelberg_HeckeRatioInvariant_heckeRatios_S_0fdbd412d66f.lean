-- Prove2me | Theorems.hex_b3.hex_12.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_S_0fdbd412d66f
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_S_0fdbd412d66f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:20.004828+00:00
-- url     : https://prove2.me/theorems/b3125337-4cf8-5749-8999-53e8e9f970d4
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios S 0fdbd412d66f: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios S 0fdbd412d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios S 0fdbd412d66f construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios S 0fdbd412d66f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L125-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L125-L190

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_S_0fdbd412d66f (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    heckeRatios ⟨p, hp.pos⟩ (ModularGroup.S • τ) = heckeRatios ⟨p, hp.pos⟩ τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«heckeRatios_S» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_S_0fdbd412d66f
