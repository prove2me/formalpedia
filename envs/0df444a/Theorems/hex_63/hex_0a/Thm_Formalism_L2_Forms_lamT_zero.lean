-- Prove2me | Theorems.hex_63.hex_0a.Thm_Formalism_L2_Forms_lamT_zero
-- name    : Formalism.L2.Forms.lamT_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:39:43.242421+00:00
-- url     : https://prove2.me/theorems/630a42c7-94b4-5dd8-a76f-55ba4c7c34f8
-- title:
--   Forms: lam T zero
-- statement:
--   The Forms construction uses the lam T zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedStep.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedStep.lean#L64-L66

import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_5d.hex_e0.Def_Formalism_LocalToGlobal_HermitianForms_DetShiftShW
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable (D : D7)
variable {D}

theorem Formalism.L2.Forms.lamT_zero (u : D.what₂.Word) : lamT u 0 = (D.fm u).lam 0 := by sorry
