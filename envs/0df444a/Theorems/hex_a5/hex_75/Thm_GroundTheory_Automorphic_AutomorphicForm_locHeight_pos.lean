-- Prove2me | Theorems.hex_a5.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_pos
-- name    : GroundTheory.Automorphic.AutomorphicForm.locHeight_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:15:38.405127+00:00
-- url     : https://prove2.me/theorems/a575f51a-7b4b-56e5-af1d-c91fb2af16a4
-- title:
--   Automorphic Form: loc Height pos
-- statement:
--   The Automorphic Form construction uses the loc Height pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L24-L25

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {E : Type*} [NormedField E] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.locHeight_pos (g : GL (Fin n) E) : 0 < locHeight g := by sorry
