-- Prove2me | Theorems.hex_53.hex_fd.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_finprod_locHeight
-- name    : GroundTheory.Automorphic.AutomorphicForm.one_le_finprod_locHeight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:15:37.088464+00:00
-- url     : https://prove2.me/theorems/53fd41a8-faf1-5f24-9084-4f7c88253a8a
-- title:
--   Automorphic Form: one le finprod loc Height
-- statement:
--   The Automorphic Form construction uses the one le finprod loc Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L146-L149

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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.one_le_finprod_locHeight (g : AdelicGLn.AdelicGL K n) :
    1 ≤ ∏ᶠ v : HeightOneSpectrum (𝓞 K), locHeight (finAt v g) := by sorry
