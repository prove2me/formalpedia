-- Prove2me | Theorems.hex_c8.hex_dd.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_toSub_bcfee4abd740
-- name    : P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_toSub_bcfee4abd740
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:07.028284+00:00
-- url     : https://prove2.me/theorems/c8dd2ba8-5f19-5c3c-b05e-4f3bb02d41b4
-- title:
--   P2 M Ground Theory Automorphic Unitary Admissible   mem to Sub bcfee4abd740: P2 M Ground Theory Automorphic Unitary Admissible   mem to Sub bcfee4abd740
-- statement:
--   The P2 M Ground Theory Automorphic Unitary Admissible   mem to Sub bcfee4abd740 construction uses the P2 M Ground Theory Automorphic Unitary Admissible   mem to Sub bcfee4abd740 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L220-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L220-L223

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

theorem P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_toSub_bcfee4abd740 (M : h.GKModule K V) (m : Submodule (MonoidAlgebra ℂ K) M.σ.asModule) (k : K)
    {v : V} (hv : v ∈ toSub M m) : M.σ k v ∈ toSub M m := by sorry

alias «GroundTheory».«Automorphic».«UnitaryAdmissible».«σ_mem_toSub» := P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_toSub_bcfee4abd740
