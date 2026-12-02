-- Prove2me | Theorems.hex_98.hex_81.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_of_stable_679799a63dd9
-- name    : P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_of_stable_679799a63dd9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:09.463365+00:00
-- url     : https://prove2.me/theorems/9881ab55-7ad2-5c37-a019-2b9a6f6c46c2
-- title:
--   P2 M Ground Theory Automorphic Unitary Admissible   mem of stable 679799a63dd9: P2 M Ground Theory Automorphic Unitary Admissible   mem of stable 679799a63dd9
-- statement:
--   The P2 M Ground Theory Automorphic Unitary Admissible   mem of stable 679799a63dd9 construction uses the P2 M Ground Theory Automorphic Unitary Admissible   mem of stable 679799a63dd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L165-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L165-L177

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

theorem P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_of_stable_679799a63dd9 (M : h.GKModule K V) {F : Submodule ℂ V}
    (hF : ∀ k, ∀ v ∈ F, M.σ k v ∈ F) {Z : h.lieSubalgebra}
    (hZ : ∀ t : ℝ, h.expG (t • h.ofLie Z) ∈ K) {v : V} (hv : v ∈ F) : M.ρ Z v ∈ F := by sorry

alias «GroundTheory».«Automorphic».«UnitaryAdmissible».«ρ_mem_of_stable» := P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_of_stable_679799a63dd9
