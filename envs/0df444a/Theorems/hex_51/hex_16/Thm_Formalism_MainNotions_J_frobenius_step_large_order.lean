-- Prove2me | Theorems.hex_51.hex_16.Thm_Formalism_MainNotions_J_frobenius_step_large_order
-- name    : Formalism.MainNotions.J.frobenius_step_large_order
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:15:50.601867+00:00
-- url     : https://prove2.me/theorems/51160f42-1613-406d-a22a-2be776a20ebf
-- title:
--   J: frobenius step large order
-- statement:
--   The J construction uses the frobenius step large order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L72-L73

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

theorem Formalism.MainNotions.J.frobenius_step_large_order {p : ℕ} (hp : IsResidueClassZero D p) : stepP D p = hP D p := by sorry
