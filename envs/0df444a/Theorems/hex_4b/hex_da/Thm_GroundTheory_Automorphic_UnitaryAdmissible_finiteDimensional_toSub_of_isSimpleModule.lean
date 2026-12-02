-- Prove2me | Theorems.hex_4b.hex_da.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_toSub_of_isSimpleModule
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_toSub_of_isSimpleModule
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:11.106268+00:00
-- url     : https://prove2.me/theorems/4bdaa3a8-98fa-5d6e-b91f-0d49fc788878
-- title:
--   Unitary Admissible: finite Dimensional to Sub of is Simple Module
-- statement:
--   The Unitary Admissible construction uses the finite Dimensional to Sub of is Simple Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L333-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L333-L372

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_toSub_of_isSimpleModule (M : h.GKModule K V)
    {S : Submodule (MonoidAlgebra ℂ K) M.σ.asModule} (hS : IsSimpleModule (MonoidAlgebra ℂ K) S) :
    FiniteDimensional ℂ (toSub M S) ∧ Nontrivial (toSub M S) := by sorry
