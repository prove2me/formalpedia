-- Prove2me | Theorems.hex_ce.hex_1c.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_add_left
-- name    : GroundTheory.Automorphic.SchurOrthogonality.herm_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:48.117891+00:00
-- url     : https://prove2.me/theorems/ce1c7145-2ed2-438f-a596-ceb90e4106fa
-- title:
--   Schur Orthogonality: herm add left
-- statement:
--   The Schur Orthogonality construction uses the herm add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L495-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L495-L502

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
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}

theorem GroundTheory.Automorphic.SchurOrthogonality.herm_add_left (hπ2 : IsSquareIntegrable Z ν π) (hπs : IsSmooth π)
    (φ₀ : smoothVectors (Representation.dual π)) (v₁ v₂ w : V) :
    herm Z ν π φ₀ (v₁ + v₂) w = herm Z ν π φ₀ v₁ w + herm Z ν π φ₀ v₂ w := by sorry
