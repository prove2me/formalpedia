-- Prove2me | Theorems.hex_8e.hex_b3.Thm_Formalism_MainNotions_J_aTop_eq
-- name    : Formalism.MainNotions.J.aTop_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:30.329346+00:00
-- url     : https://prove2.me/theorems/8eb3e1be-3326-57bb-a5ab-901dfe65b244
-- title:
--   J: a Top eq
-- statement:
--   The J construction uses the a Top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L142-L150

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

theorem Formalism.MainNotions.J.aTop_eq (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    (((D.fm u).aTop τ : ℤ) : ℝ) = ((flipTwoThree.lamCol D u τ 0 : ℚ) : ℝ) := by sorry
