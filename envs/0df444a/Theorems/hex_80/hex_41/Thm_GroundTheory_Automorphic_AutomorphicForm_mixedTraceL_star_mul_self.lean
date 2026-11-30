-- Prove2me | Theorems.hex_80.hex_41.Thm_GroundTheory_Automorphic_AutomorphicForm_mixedTraceL_star_mul_self
-- name    : GroundTheory.Automorphic.AutomorphicForm.mixedTraceL_star_mul_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:14.133171+00:00
-- url     : https://prove2.me/theorems/804186df-b76a-5fac-8217-1bf51e83243b
-- title:
--   Automorphic Form: mixed Trace L star mul self
-- statement:
--   The Automorphic Form construction uses the mixed Trace L star mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L39-L47

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical

theorem GroundTheory.Automorphic.AutomorphicForm.mixedTraceL_star_mul_self (x : mixedSpace K) :
    mixedTraceL K (star x * x) = (∑ v, x.1 v ^ 2) + ∑ v, ‖x.2 v‖ ^ 2 := by sorry
