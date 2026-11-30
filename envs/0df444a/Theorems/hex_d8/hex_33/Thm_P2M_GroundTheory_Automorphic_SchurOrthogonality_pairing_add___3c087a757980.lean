-- Prove2me | Theorems.hex_d8.hex_33.Thm_P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_add___3c087a757980
-- name    : P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_add___3c087a757980
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:49:16.615321+00:00
-- url     : https://prove2.me/theorems/d833ef1c-13e1-5989-9f57-a6a2e41712fe
-- title:
--   P2 M Ground Theory Automorphic Schur Orthogonality pairing add   3c087a757980: P2 M Ground Theory Automorphic Schur Orthogonality pairing add   3c087a757980
-- statement:
--   The P2 M Ground Theory Automorphic Schur Orthogonality pairing add   3c087a757980 construction uses the P2 M Ground Theory Automorphic Schur Orthogonality pairing add   3c087a757980 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L256-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L256-L265

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν} {π : Representation ℂ G V} {σ : Representation ℂ G W}
  [ν.IsInvInvariant] (hπ : IsSquareIntegrable Z ν π) (hσ : IsSquareIntegrable Z ν σ)
  (hc : SameCentralCharacter Z π σ) (hπs : IsSmooth π) (hσs : IsSmooth σ)
include hπ hσ hc hπs hσs

theorem P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_add___3c087a757980 (v : V) (φ₁ φ₂ : smoothVectors (Representation.dual π)) (w : W)
    (ψ : smoothVectors (Representation.dual σ)) :
    pairing Z ν π σ v ((φ₁ + φ₂ : smoothVectors (Representation.dual π)) : Module.Dual ℂ V) w ψ =
      pairing Z ν π σ v φ₁ w ψ + pairing Z ν π σ v φ₂ w ψ := by sorry

alias «GroundTheory».«Automorphic».«SchurOrthogonality».«pairing_add_φ» := P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_add___3c087a757980
