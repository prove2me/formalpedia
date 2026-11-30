-- Prove2me | Theorems.hex_8c.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_locHeight
-- name    : GroundTheory.Automorphic.AutomorphicForm.one_le_locHeight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:14.518128+00:00
-- url     : https://prove2.me/theorems/8c4e1f1f-a2ad-5852-9282-836615962535
-- title:
--   Automorphic Form: one le loc Height
-- statement:
--   The Automorphic Form construction uses the one le loc Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L22-L22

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

theorem GroundTheory.Automorphic.AutomorphicForm.one_le_locHeight (g : GL (Fin n) E) : 1 ≤ locHeight g := by sorry
