-- Prove2me | Theorems.hex_64.hex_a2.Thm_GroundTheory_Automorphic_algebraMap_inv_mul_natCast
-- name    : GroundTheory.Automorphic.algebraMap_inv_mul_natCast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:35.55425+00:00
-- url     : https://prove2.me/theorems/64a2b657-5d14-5686-ba5a-6f6c90b977b3
-- title:
--   Automorphic: algebra Map inv mul nat Cast
-- statement:
--   The Automorphic construction uses the algebra Map inv mul nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L106-L109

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

theorem GroundTheory.Automorphic.algebraMap_inv_mul_natCast (hM : 0 < M) :
    algebraMap K 𝔸[K] ((M : K)⁻¹) * (M : 𝔸[K]) = 1 := by sorry
