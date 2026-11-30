-- Prove2me | Theorems.hex_c7.hex_44.Thm_GroundTheory_Automorphic_AutomorphicForm_mixedTraceL_star_mul_self_pos
-- name    : GroundTheory.Automorphic.AutomorphicForm.mixedTraceL_star_mul_self_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:57:13.718593+00:00
-- url     : https://prove2.me/theorems/c74427c0-b763-5e9f-a296-e1929c27e452
-- title:
--   Automorphic Form: mixed Trace L star mul self pos
-- statement:
--   The Automorphic Form construction uses the mixed Trace L star mul self pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L54-L70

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

theorem GroundTheory.Automorphic.AutomorphicForm.mixedTraceL_star_mul_self_pos {x : mixedSpace K} (hx : x ≠ 0) :
    0 < mixedTraceL K (star x * x) := by sorry
