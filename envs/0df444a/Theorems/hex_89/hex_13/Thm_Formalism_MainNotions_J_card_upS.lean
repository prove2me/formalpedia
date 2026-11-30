-- Prove2me | Theorems.hex_89.hex_13.Thm_Formalism_MainNotions_J_card_upS
-- name    : Formalism.MainNotions.J.card_upS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:46:36.902935+00:00
-- url     : https://prove2.me/theorems/8913cbe9-03ba-525e-9842-7782b281d595
-- title:
--   J: card up S
-- statement:
--   The J construction uses the card up S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLp.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLp.lean#L62-L71

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_fc.hex_86.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLp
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
open Finset Matrix

theorem Formalism.MainNotions.J.card_upS (n : ℕ) : (upS n).card = n * (n - 1) / 2 := by sorry
