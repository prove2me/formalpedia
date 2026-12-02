-- Prove2me | Theorems.hex_7d.hex_b8.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul___0e7a33d84152
-- name    : P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul___0e7a33d84152
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:06.992887+00:00
-- url     : https://prove2.me/theorems/7db8a2ce-8b50-5049-8f31-7fed867506c5
-- title:
--   P2 M Ground Theory Automorphic Unitary Admissible   mul   0e7a33d84152: P2 M Ground Theory Automorphic Unitary Admissible   mul   0e7a33d84152
-- statement:
--   The P2 M Ground Theory Automorphic Unitary Admissible   mul   0e7a33d84152 construction uses the P2 M Ground Theory Automorphic Unitary Admissible   mul   0e7a33d84152 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L79-L81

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

theorem P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul___0e7a33d84152 (M : h.GKModule K V) (k : K) (Y : h.lieSubalgebra) :
    M.σ k * M.ρ Y = M.ρ (h.AdLie (k : G) Y) * M.σ k := by sorry

alias «GroundTheory».«Automorphic».«UnitaryAdmissible».«σ_mul_ρ» := P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul___0e7a33d84152
