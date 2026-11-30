-- Prove2me | Theorems.hex_81.hex_0f.Thm_Formalism_MainNotions_J_gBig_of_sizes
-- name    : Formalism.MainNotions.J.gBig_of_sizes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:15:58.191917+00:00
-- url     : https://prove2.me/theorems/810f002a-f7d3-4899-985c-c66f3be5caeb
-- title:
--   J: g Big of sizes
-- statement:
--   The J construction uses the g Big of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLu.lean#L29-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLu.lean#L29-L63

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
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
open NumberField Formalism.BasicNotions

theorem Formalism.MainNotions.J.gBig_of_sizes {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) : StandardLattice.GBig D := by sorry
