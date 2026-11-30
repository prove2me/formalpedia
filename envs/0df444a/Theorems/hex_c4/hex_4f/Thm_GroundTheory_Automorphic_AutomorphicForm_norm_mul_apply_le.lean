-- Prove2me | Theorems.hex_c4.hex_4f.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_mul_apply_le
-- name    : GroundTheory.Automorphic.AutomorphicForm.norm_mul_apply_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:17.993425+00:00
-- url     : https://prove2.me/theorems/c44f8559-ce1a-5a0e-9a58-8130e5aeb971
-- title:
--   Automorphic Form: norm mul apply le
-- statement:
--   The Automorphic Form construction uses the norm mul apply le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L68-L74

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

theorem GroundTheory.Automorphic.AutomorphicForm.norm_mul_apply_le (a b : Matrix (Fin n) (Fin n) E) {A B : ℝ} (hA : ∀ i j, ‖a i j‖ ≤ A)
    (hB : ∀ i j, ‖b i j‖ ≤ B) (hA0 : 0 ≤ A) (i j : Fin n) : ‖(a * b) i j‖ ≤ n * (A * B) := by sorry
