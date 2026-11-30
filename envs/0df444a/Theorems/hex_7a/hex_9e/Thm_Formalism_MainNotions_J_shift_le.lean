-- Prove2me | Theorems.hex_7a.hex_9e.Thm_Formalism_MainNotions_J_shift_le
-- name    : Formalism.MainNotions.J.shift_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:17.838688+00:00
-- url     : https://prove2.me/theorems/7a9edb8e-bb2c-5e54-ad39-66a49a1c1382
-- title:
--   J: shift le
-- statement:
--   The J construction uses the shift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L102-L110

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

theorem Formalism.MainNotions.J.shift_le {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : NumsL D L Cn cL) (u : D.what₂.Word) (i : ℕ)
    (hi : i ≤ D.R.m) : ((i * (D.R.t + 1) / 2 : ℕ) : ℝ) ≤ L.sc.b' := by sorry
