-- Prove2me | Theorems.hex_ce.hex_bf.Thm_Formalism_MainNotions_J_fifthLevelSizes_of_weights
-- name    : Formalism.MainNotions.J.fifthLevelSizes_of_weights
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:20.80657+00:00
-- url     : https://prove2.me/theorems/cebf14d7-3dc1-4115-ae2b-ed9f7d0a03e5
-- title:
--   J: fifth Level Sizes of weights
-- statement:
--   The J construction uses the fifth Level Sizes of weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L211-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L211-L247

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

theorem Formalism.MainNotions.J.fifthLevelSizes_of_weights {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : NumsL D L Cn cL) (hW : WtsL D L Cn) :
    LevelPrimeSizeBounds D L 9 := by sorry
