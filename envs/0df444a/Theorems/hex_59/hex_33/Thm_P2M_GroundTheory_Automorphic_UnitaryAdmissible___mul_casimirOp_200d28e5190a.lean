-- Prove2me | Theorems.hex_59.hex_33.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul_casimirOp_200d28e5190a
-- name    : P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul_casimirOp_200d28e5190a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:07.920151+00:00
-- url     : https://prove2.me/theorems/5933114d-0403-50ad-903f-b78058a58b45
-- title:
--   P2 M Ground Theory Automorphic Unitary Admissible   mul casimir Op 200d28e5190a: P2 M Ground Theory Automorphic Unitary Admissible   mul casimir Op 200d28e5190a
-- statement:
--   The P2 M Ground Theory Automorphic Unitary Admissible   mul casimir Op 200d28e5190a construction uses the P2 M Ground Theory Automorphic Unitary Admissible   mul casimir Op 200d28e5190a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L90-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L90-L157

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]

theorem P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul_casimirOp_200d28e5190a [DecidableEq ι] (M : h.GKModule K V)
    {B : LinearMap.BilinForm ℝ h.lieSubalgebra} {b : Module.Basis ι ℝ h.lieSubalgebra} {ε : ι → ℝ}
    (hε : ∀ i, ε i * ε i = 1) (horth : ∀ i j, B (b i) (b j) = if i = j then ε i else 0)
    (hsymm : ∀ X Y, B X Y = B Y X)
    (hAd : ∀ k : K, ∀ X Y, B (h.AdLie (k : G) X) (h.AdLie (k : G) Y) = B X Y) (k : K) :
    M.σ k * casimirOp M b ε = casimirOp M b ε * M.σ k := by sorry

alias «GroundTheory».«Automorphic».«UnitaryAdmissible».«σ_mul_casimirOp» := P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul_casimirOp_200d28e5190a
