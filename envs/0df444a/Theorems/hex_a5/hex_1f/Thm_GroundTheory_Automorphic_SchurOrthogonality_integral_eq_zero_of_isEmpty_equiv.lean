-- Prove2me | Theorems.hex_a5.hex_1f.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_eq_zero_of_isEmpty_equiv
-- name    : GroundTheory.Automorphic.SchurOrthogonality.integral_eq_zero_of_isEmpty_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:18:34.392143+00:00
-- url     : https://prove2.me/theorems/a51f127e-b397-4876-bf71-0c4da9a4b985
-- title:
--   Schur Orthogonality: integral eq zero of is Empty equiv
-- statement:
--   The Schur Orthogonality construction uses the integral eq zero of is Empty equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L402-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L402-L418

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
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}

theorem GroundTheory.Automorphic.SchurOrthogonality.integral_eq_zero_of_isEmpty_equiv (hπ : IsAdmissible π) (hσ : IsAdmissible σ)
    [π.IsIrreducible] [σ.IsIrreducible] (hπ2 : IsSquareIntegrable Z ν π)
    (hσ2 : IsSquareIntegrable Z ν σ) (hc : SameCentralCharacter Z π σ)
    (hne : IsEmpty (π.Equiv σ)) (v : V) (φ : smoothVectors (Representation.dual π)) (w : W)
    (ψ : smoothVectors (Representation.dual σ)) :
    ∫ q : G ⧸ Z, (φ : Module.Dual ℂ V) (π q.out v) * (ψ : Module.Dual ℂ W) (σ q.out⁻¹ w) ∂ν =
      0 := by sorry
