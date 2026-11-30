-- Prove2me | Theorems.hex_5b.hex_c0.Thm_GroundTheory_Automorphic_isCompact_scaledInfSet
-- name    : GroundTheory.Automorphic.isCompact_scaledInfSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:01:32.112017+00:00
-- url     : https://prove2.me/theorems/5bc0597d-9ba0-5d50-925b-9e6eb2e2ed62
-- title:
--   Automorphic: is Compact scaled Inf Set
-- statement:
--   The Automorphic construction uses the is Compact scaled Inf Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L171-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L171-L172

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

theorem GroundTheory.Automorphic.isCompact_scaledInfSet (M : ℕ) : IsCompact (scaledInfSet K M) := by sorry
