-- Prove2me | Theorems.hex_4f.hex_a0.Thm_P2M_RH_UpperTheory_V_LinAlg_simEig_cc95c21f82a59263
-- name    : P2M_RH_UpperTheory_V_LinAlg_simEig_cc95c21f82a59263
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:56:05.451904+00:00
-- url     : https://prove2.me/theorems/4fa0817a-5f5d-5eed-88e3-40fa9ad9c6df
-- title:
--   P2 M RH Upper Theory V Lin Alg sim Eig cc95c21f82a59263: P2 M RH Upper Theory V Lin Alg sim Eig cc95c21f82a59263
-- statement:
--   The P2 M RH Upper Theory V Lin Alg sim Eig cc95c21f82a59263 construction uses the P2 M RH Upper Theory V Lin Alg sim Eig cc95c21f82a59263 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SimultaneousEigenvectors/SimEig.lean#L4-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SimultaneousEigenvectors/SimEig.lean#L4-L9

import Mathlib
import Definitions.hex_bb.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SimultaneousEigenvectors
import Definitions.hex_bf.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SimultaneousEigenvectors_SimEig
import Theorems.hex_83.hex_cb.Thm_UpperTheory_Reformulated_B_SimultaneousEigenvectorInvariantSubspace_simEig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_RH_UpperTheory_V_LinAlg_simEig_cc95c21f82a59263 :
    ∀ {K M : Type} [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
        {J : Type} (T : J → Module.End K M), (∀ i j : J, T i * T j = T j * T i) →
        ∀ (d : ℕ) (U : Submodule K M), Module.finrank K U = d → U ≠ ⊥ → (∀ j : J, ∀ x ∈ U, T j x ∈ U) →
        ∃ v ∈ U, v ≠ 0 ∧ ∀ j : J, ∃ c : K, T j v = c • v := by sorry

alias «UpperTheory».«V».«LinAlg».«simEig» := P2M_RH_UpperTheory_V_LinAlg_simEig_cc95c21f82a59263
