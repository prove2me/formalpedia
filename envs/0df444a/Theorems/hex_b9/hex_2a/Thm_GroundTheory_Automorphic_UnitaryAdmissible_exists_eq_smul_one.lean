-- Prove2me | Theorems.hex_b9.hex_2a.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_eq_smul_one
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.exists_eq_smul_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:09.385055+00:00
-- url     : https://prove2.me/theorems/b92a9589-4e99-5314-af98-d5663e9fc14f
-- title:
--   Unitary Admissible: exists eq smul one
-- statement:
--   The Unitary Admissible construction uses the exists eq smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L25-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L25-L67

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open Module Set GKTensor
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
variable [CompactSpace K] {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [TotallyDisconnectedSpace L] {V : Type*} [AddCommGroup V]
  [Module ℂ V]

theorem GroundTheory.Automorphic.UnitaryAdmissible.exists_eq_smul_one (Mx : GKLModule h K L V) (hirr : Mx.IsIrreducible)
    (T : Module.End ℂ V) (hρ : ∀ X, Mx.gk.ρ X * T = T * Mx.gk.ρ X)
    (hσ : ∀ k, Mx.gk.σ k * T = T * Mx.gk.σ k) (hτ : ∀ g, Mx.τ g * T = T * Mx.τ g)
    (hfin : ∀ v : V, ∃ F : Submodule ℂ V, FiniteDimensional ℂ F ∧ v ∈ F ∧ ∀ w ∈ F, T w ∈ F) :
    ∃ c : ℂ, T = c • 1 := by sorry
