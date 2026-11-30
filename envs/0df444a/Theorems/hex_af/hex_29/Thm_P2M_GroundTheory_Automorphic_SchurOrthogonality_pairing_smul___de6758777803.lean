-- Prove2me | Theorems.hex_af.hex_29.Thm_P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul___de6758777803
-- name    : P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul___de6758777803
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:07.850748+00:00
-- url     : https://prove2.me/theorems/af296fb7-0e19-480d-8392-f3139daf9010
-- title:
--   P2 M Ground Theory Automorphic Schur Orthogonality pairing smul   de6758777803: P2 M Ground Theory Automorphic Schur Orthogonality pairing smul   de6758777803
-- statement:
--   The P2 M Ground Theory Automorphic Schur Orthogonality pairing smul   de6758777803 construction uses the P2 M Ground Theory Automorphic Schur Orthogonality pairing smul   de6758777803 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L267-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L267-L276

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

theorem P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul___de6758777803 (c : ℂ) (v : V) (φ : smoothVectors (Representation.dual π)) (w : W)
    (ψ : Module.Dual ℂ W) :
    pairing Z ν π σ v ((c • φ : smoothVectors (Representation.dual π)) : Module.Dual ℂ V) w ψ =
      c * pairing Z ν π σ v φ w ψ := by sorry

alias «GroundTheory».«Automorphic».«SchurOrthogonality».«pairing_smul_φ» := P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul___de6758777803
