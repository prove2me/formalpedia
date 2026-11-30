-- Prove2me | Theorems.hex_a9.hex_89.Thm_GroundTheory_Automorphic_GodementJacquet_apply_fixedProj_of_invariant
-- name    : GroundTheory.Automorphic.GodementJacquet.apply_fixedProj_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:46.337353+00:00
-- url     : https://prove2.me/theorems/a9891eda-d8e3-58d7-ac3f-330ae9e37118
-- title:
--   Godement Jacquet: apply fixed Proj of invariant
-- statement:
--   The Godement Jacquet construction uses the apply fixed Proj of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEHeightsilinear.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEHeightsilinear.lean#L18-L25

import Mathlib
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open SchurOrthogonality
variable {𝔊 : Type*} [Group 𝔊] [TopologicalSpace 𝔊] [IsTopologicalGroup 𝔊] [LocallyCompactSpace 𝔊]
  [T2Space 𝔊] [TotallyDisconnectedSpace 𝔊]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ 𝔊 W}

theorem GroundTheory.Automorphic.GodementJacquet.apply_fixedProj_of_invariant (hρ : IsSmooth ρ) {K : Subgroup 𝔊}
    (hKc : IsCompact (K : Set 𝔊)) (hKo : IsOpen (K : Set 𝔊)) {f : W →ₗ[ℂ] ℂ}
    (hf : ∀ k ∈ K, ∀ w, f (ρ k w) = f w) (w : W) :
    f (fixedProj ρ hρ hKc hKo w) = f w := by sorry
