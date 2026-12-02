-- Prove2me | Theorems.hex_82.hex_c9.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_aeval_eq_zero_of_mem_isotypic
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.exists_aeval_eq_zero_of_mem_isotypic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:09.39624+00:00
-- url     : https://prove2.me/theorems/82c9cfb8-1b85-5bb6-aa09-5fe869164d49
-- title:
--   Unitary Admissible: exists aeval eq zero of mem isotypic
-- statement:
--   The Unitary Admissible construction uses the exists aeval eq zero of mem isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L374-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L374-L406

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GroundTheory.Automorphic.UnitaryAdmissible.exists_aeval_eq_zero_of_mem_isotypic (M : h.GKModule K V) {ι : Type*} [Fintype ι]
    (Z : ι → h.lieSubalgebra) (hZ : ∀ i (t : ℝ), h.expG (t • h.ofLie (Z i)) ∈ K)
    {c : Submodule (MonoidAlgebra ℂ K) M.σ.asModule}
    (hc : c ∈ isotypicComponents (MonoidAlgebra ℂ K) M.σ.asModule) :
    ∃ q : Polynomial ℂ, q.Monic ∧ 0 < q.natDegree ∧
      ∀ v : V, M.σ.asModuleEquiv.symm v ∈ c →
        Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) q v = 0 := by sorry
