-- Prove2me | Theorems.hex_ca.hex_6e.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_invariant_hermitian
-- name    : GroundTheory.Automorphic.SchurOrthogonality.exists_invariant_hermitian
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:51:05.445727+00:00
-- url     : https://prove2.me/theorems/ca6e64cf-8589-4dc4-8c08-76a83a3fee39
-- title:
--   Schur Orthogonality: exists invariant hermitian
-- statement:
--   The Schur Orthogonality construction uses the exists invariant hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L704-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L704-L716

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
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}

theorem GroundTheory.Automorphic.SchurOrthogonality.exists_invariant_hermitian (hπ : IsAdmissible π) [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) :
    ∃ B : V → V → ℂ, (∀ v₁ v₂ w, B (v₁ + v₂) w = B v₁ w + B v₂ w) ∧
      (∀ (c : ℂ) v w, B (c • v) w = c * B v w) ∧ (∀ v w, B w v = conj (B v w)) ∧
      (∀ h v w, B (π h v) (π h w) = B v w) ∧ ∀ v, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0 := by sorry
