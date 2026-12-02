-- Prove2me | Theorems.hex_ab.hex_5a.Thm_GroundTheory_Automorphic_UnitaryAdmissible_aeval_eq_zero_of_equiv
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.aeval_eq_zero_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:13.123166+00:00
-- url     : https://prove2.me/theorems/ab5ad8ec-d207-50f3-b077-4c23f3fb1896
-- title:
--   Unitary Admissible: aeval eq zero of equiv
-- statement:
--   The Unitary Admissible construction uses the aeval eq zero of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L264-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L264-L331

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

theorem GroundTheory.Automorphic.UnitaryAdmissible.aeval_eq_zero_of_equiv (M : h.GKModule K V) {ι : Type*} [Fintype ι]
    (Z : ι → h.lieSubalgebra) (hZ : ∀ i (t : ℝ), h.expG (t • h.ofLie (Z i)) ∈ K)
    {S m : Submodule (MonoidAlgebra ℂ K) M.σ.asModule} (g : m ≃ₗ[MonoidAlgebra ℂ K] S)
    (q : Polynomial ℂ)
    (hq : ∀ v ∈ toSub M S, Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) q v = 0)
    {x : M.σ.asModule} (hx : x ∈ m) :
    Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) q (M.σ.asModuleEquiv x) = 0 := by sorry
