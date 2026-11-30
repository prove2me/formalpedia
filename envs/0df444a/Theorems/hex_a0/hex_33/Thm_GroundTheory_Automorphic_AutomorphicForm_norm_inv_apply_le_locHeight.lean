-- Prove2me | Theorems.hex_a0.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_inv_apply_le_locHeight
-- name    : GroundTheory.Automorphic.AutomorphicForm.norm_inv_apply_le_locHeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:15:11.922798+00:00
-- url     : https://prove2.me/theorems/a0333d97-bd6e-5084-a629-92b7917ea22c
-- title:
--   Automorphic Form: norm inv apply le loc Height
-- statement:
--   The Automorphic Form construction uses the norm inv apply le loc Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L35-L41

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

theorem GroundTheory.Automorphic.AutomorphicForm.norm_inv_apply_le_locHeight (g : GL (Fin n) E) (i j : Fin n) :
    ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j‖ ≤ locHeight g := by sorry
