-- Prove2me | Theorems.hex_cd.hex_12.Thm_Formalism_MainNotions_J_amax_le
-- name    : Formalism.MainNotions.J.amax_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:27.318539+00:00
-- url     : https://prove2.me/theorems/cd125ad3-8b09-5c91-b04f-97828a638ce7
-- title:
--   J: amax le
-- statement:
--   The J construction uses the amax le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L166-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L166-L183

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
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

theorem Formalism.MainNotions.J.amax_le {D : D7} {L : SizeData₂ D} {Cn : ℝ} (hW : WtsL D L Cn) (u : D.what₂.Word) :
    (product_first_zeroth_parts.amax D u : ℝ) ≤ 2 * L.sc.a := by sorry
