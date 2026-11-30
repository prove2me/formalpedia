-- Prove2me | Theorems.hex_99.hex_8c.Thm_GroundTheory_Automorphic_AutomorphicForm_finite_mulSupport_locHeight_finAt
-- name    : GroundTheory.Automorphic.AutomorphicForm.finite_mulSupport_locHeight_finAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:15:14.127026+00:00
-- url     : https://prove2.me/theorems/998c5541-ab6b-5624-b54f-7238af4ce839
-- title:
--   Automorphic Form: finite mul Support loc Height fin At
-- statement:
--   The Automorphic Form construction uses the finite mul Support loc Height fin At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L135-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L135-L140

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

theorem GroundTheory.Automorphic.AutomorphicForm.finite_mulSupport_locHeight_finAt (g : AdelicGLn.AdelicGL K n) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) => locHeight (finAt v g)).Finite := by sorry
