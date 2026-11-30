-- Prove2me | Theorems.hex_af.hex_e4.Thm_GroundTheory_Automorphic_GodementJacquet_exists_smul_of_bilinear
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_smul_of_bilinear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:45.495127+00:00
-- url     : https://prove2.me/theorems/afe413ca-19e7-5631-998d-94df59a7adc9
-- title:
--   Godement Jacquet: exists smul of bilinear
-- statement:
--   The Godement Jacquet construction uses the exists smul of bilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEHeightsilinear.lean#L27-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEHeightsilinear.lean#L27-L132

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

theorem GroundTheory.Automorphic.GodementJacquet.exists_smul_of_bilinear (hρ : IsAdmissible ρ) [ρ.IsIrreducible] {K : Subgroup 𝔊}
    (hKc : IsCompact (K : Set 𝔊)) (hKo : IsOpen (K : Set 𝔊))
    (b : W →ₗ[ℂ] smoothVectors (Representation.dual ρ) →ₗ[ℂ] ℂ)
    (hinvR : ∀ u ∈ fixedVectors ρ K, ∀ k ∈ K, ∀ l, b u (contragredient ρ k l) = b u l)
    (hinvL : ∀ l ∈ fixedVectors (contragredient ρ) K, ∀ k ∈ K, ∀ w, b (ρ k w) l = b w l)
    (hcomm : ∀ u ∈ fixedVectors ρ K, ∀ l ∈ fixedVectors (contragredient ρ) K, ∀ z,
      b (ρ z u) l = b u (contragredient ρ z⁻¹ l)) :
    ∃ c : ℂ, ∀ u ∈ fixedVectors ρ K, ∀ l : smoothVectors (Representation.dual ρ),
      b u l = c * (l : Module.Dual ℂ W) u := by sorry
