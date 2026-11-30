-- Prove2me | Theorems.hex_82.hex_69.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_eq_one
-- name    : GroundTheory.Automorphic.AutomorphicForm.locHeight_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:15:37.817124+00:00
-- url     : https://prove2.me/theorems/82693439-cd34-5cff-9de2-42c855921c4c
-- title:
--   Automorphic Form: loc Height eq one
-- statement:
--   The Automorphic Form construction uses the loc Height eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L115-L119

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

theorem GroundTheory.Automorphic.AutomorphicForm.locHeight_eq_one {g : GL (Fin n) E}
    (h₁ : ∀ i j, ‖(g : Matrix (Fin n) (Fin n) E) i j‖ ≤ 1)
    (h₂ : ∀ i j, ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j‖ ≤ 1) :
    locHeight g = 1 := by sorry
