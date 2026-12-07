-- Prove2me | Theorems.hex_bf.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_esymm_36311c4c1faa
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_esymm_36311c4c1faa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:01.772588+00:00
-- url     : https://prove2.me/theorems/bf462bce-4af7-5e31-aed8-efcdaded7a4c
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable esymm 36311c4c1faa: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable esymm 36311c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable esymm 36311c4c1faa construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable esymm 36311c4c1faa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioHolo.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioHolo.lean#L35-L49

import Mathlib
import Definitions.hex_b5.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioHolo
import Definitions.hex_6f.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioHolo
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
open UpperHalfPlane ModularForm
open scoped Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioHolo

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_esymm_36311c4c1faa (s : Multiset (ℍ → ℂ))
    (hs : ∀ f ∈ s, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (k : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ (s.map fun f ↦ f τ).esymm k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioHolo».«mdifferentiable_esymm» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_esymm_36311c4c1faa
