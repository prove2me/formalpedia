-- Prove2me | Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos
-- name    : Formalism.MainNotions.J.delta1_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:29:08.763275+00:00
-- url     : https://prove2.me/theorems/5c64ba9b-3c9e-5caa-92d7-11bcb9b45cd1
-- title:
--   J: delta1 pos
-- statement:
--   The J construction uses the delta1 pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L35-L37

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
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
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.delta1_pos (s : Scale) : 0 < s.delta1 := by sorry
