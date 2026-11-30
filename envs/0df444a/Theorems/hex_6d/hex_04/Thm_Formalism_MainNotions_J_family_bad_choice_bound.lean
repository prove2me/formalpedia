-- Prove2me | Theorems.hex_6d.hex_04.Thm_Formalism_MainNotions_J_family_bad_choice_bound
-- name    : Formalism.MainNotions.J.family_bad_choice_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:08:02.523716+00:00
-- url     : https://prove2.me/theorems/6d048ea8-57f6-554b-b9fc-2a8cee84dda2
-- title:
--   J: family bad choice bound
-- statement:
--   The J construction uses the family bad choice bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLn.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLn.lean#L15-L17

import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Definitions.hex_59.hex_b0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.family_bad_choice_bound {eps : ℝ} (Fm : FamP eps) (C0 CH : ℝ) (h : ChosenE Fm C0 CH) : LocalQuadraticParts.FewBadOrbitsFamily Fm := by sorry
