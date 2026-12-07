-- Prove2me | Theorems.hex_cb.hex_03.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_comp_affine_48f69688b335
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_comp_affine_48f69688b335
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:38.979593+00:00
-- url     : https://prove2.me/theorems/cb03f5ed-abe4-5b5c-b142-ba204c78719f
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable comp affine 48f69688b335: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable comp a
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable comp affine 48f69688b335 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo mdifferentiable comp affine 48f69688b335 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioHolo.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioHolo.lean#L14-L28

import Mathlib
import Definitions.hex_b5.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioHolo
import Definitions.hex_6f.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioHolo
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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_comp_affine_48f69688b335 {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (m : ℍ → ℍ)
    (α β : ℂ) (hm : ∀ τ : ℍ, (m τ : ℂ) = α * τ + β) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioHolo».«mdifferentiable_comp_affine» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_mdifferentiable_comp_affine_48f69688b335
