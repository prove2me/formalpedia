-- Prove2me | Theorems.hex_74.hex_47.Thm_GroundTheory_Automorphic_SchurOrthogonality_integrable_herm
-- name    : GroundTheory.Automorphic.SchurOrthogonality.integrable_herm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:04.681498+00:00
-- url     : https://prove2.me/theorems/7447cef3-2632-4091-9269-25beb792f241
-- title:
--   Schur Orthogonality: integrable herm
-- statement:
--   The Schur Orthogonality construction uses the integrable herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L484-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L484-L493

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

theorem GroundTheory.Automorphic.SchurOrthogonality.integrable_herm (hπ2 : IsSquareIntegrable Z ν π) (hπs : IsSmooth π)
    (φ₀ : smoothVectors (Representation.dual π)) (v w : V) :
    Integrable (fun q : G ⧸ Z => (φ₀ : Module.Dual ℂ V) (π q.out v) *
      conj ((φ₀ : Module.Dual ℂ V) (π q.out w))) ν := by sorry
