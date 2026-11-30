-- Prove2me | Theorems.hex_91.hex_82.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_apply_left
-- name    : GroundTheory.Automorphic.SchurOrthogonality.pairing_apply_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:52.966303+00:00
-- url     : https://prove2.me/theorems/918249ea-4197-49b1-964b-16d267962023
-- title:
--   Schur Orthogonality: pairing apply left
-- statement:
--   The Schur Orthogonality construction uses the pairing apply left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L281-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L281-L291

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
omit [ν.IsInvInvariant]
include hc

theorem GroundTheory.Automorphic.SchurOrthogonality.pairing_apply_left [ν.IsMulRightInvariant] (h : G) (v : V) (φ : Module.Dual ℂ V) (w : W)
    (ψ : smoothVectors (Representation.dual σ)) :
    pairing Z ν π σ (π h v) φ w ψ =
      pairing Z ν π σ v φ w ((contragredient σ h⁻¹ ψ : smoothVectors (Representation.dual σ)) :
        Module.Dual ℂ W) := by sorry
