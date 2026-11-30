-- Prove2me | Theorems.hex_9d.hex_16.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_integrand_mul_mem
-- name    : GroundTheory.Automorphic.SchurOrthogonality.herm_integrand_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:30.903647+00:00
-- url     : https://prove2.me/theorems/9d16fbcb-7275-5fdf-93ad-02582ce4e22a
-- title:
--   Schur Orthogonality: herm integrand mul mem
-- statement:
--   The Schur Orthogonality construction uses the herm integrand mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L472-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L472-L482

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

theorem GroundTheory.Automorphic.SchurOrthogonality.herm_integrand_mul_mem (hπ2 : IsSquareIntegrable Z ν π) (φ₀ : Module.Dual ℂ V)
    (v w : V) : ∀ g, ∀ z ∈ Z, φ₀ (π (g * z) v) * conj (φ₀ (π (g * z) w)) =
      φ₀ (π g v) * conj (φ₀ (π g w)) := by sorry
