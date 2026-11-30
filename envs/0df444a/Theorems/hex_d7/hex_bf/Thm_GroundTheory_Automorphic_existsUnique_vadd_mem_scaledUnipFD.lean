-- Prove2me | Theorems.hex_d7.hex_bf.Thm_GroundTheory_Automorphic_existsUnique_vadd_mem_scaledUnipFD
-- name    : GroundTheory.Automorphic.existsUnique_vadd_mem_scaledUnipFD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:30.240304+00:00
-- url     : https://prove2.me/theorems/d7bf7035-288e-5e74-906b-1ace09de0118
-- title:
--   Automorphic: exists Unique vadd mem scaled Unip FD
-- statement:
--   The Automorphic construction uses the exists Unique vadd mem scaled Unip FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L111-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L111-L138

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {r M : ℕ}

theorem GroundTheory.Automorphic.existsUnique_vadd_mem_scaledUnipFD (hM : 0 < M) (X : UPos n r → 𝔸[K]) :
    ∃! ξ : unipLattice K n r, ξ +ᵥ X ∈ scaledUnipFD K n r M := by sorry
