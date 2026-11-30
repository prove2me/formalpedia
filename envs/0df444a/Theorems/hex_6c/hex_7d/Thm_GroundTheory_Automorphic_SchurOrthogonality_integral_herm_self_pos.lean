-- Prove2me | Theorems.hex_6c.hex_7d.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_herm_self_pos
-- name    : GroundTheory.Automorphic.SchurOrthogonality.integral_herm_self_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:35.327141+00:00
-- url     : https://prove2.me/theorems/6c7db66f-0194-56a6-af00-d59d854fd268
-- title:
--   Schur Orthogonality: integral herm self pos
-- statement:
--   The Schur Orthogonality construction uses the integral herm self pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L574-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L574-L582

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

theorem GroundTheory.Automorphic.SchurOrthogonality.integral_herm_self_pos [ν.IsOpenPosMeasure] [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) (hπs : IsSmooth π)
    (φ₀ : smoothVectors (Representation.dual π)) (hφ : (φ₀ : Module.Dual ℂ V) ≠ 0) {v : V}
    (hv : v ≠ 0) : 0 < ∫ q : G ⧸ Z, ‖(φ₀ : Module.Dual ℂ V) (π q.out v)‖ ^ 2 ∂ν := by sorry
