-- Prove2me | Theorems.hex_aa.hex_48.Thm_Formalism_MainNotions_J_isLin_sum
-- name    : Formalism.MainNotions.J.isLin_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:23.948166+00:00
-- url     : https://prove2.me/theorems/aa487cd7-e37f-529d-8a57-201537be01b2
-- title:
--   J: is Lin sum
-- statement:
--   The J construction uses the is Lin sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSq.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSq.lean#L92-L97

import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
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
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {Z E Kap : Type} {R : Type} [CommRing R]

theorem Formalism.MainNotions.J.isLin_sum [Fintype Z] {α : Type} (s : Finset α) (f : α → MvPowerSeries Z R) (h : ∀ a ∈ s, IsLin (f a)) :
    IsLin (∑ a ∈ s, f a) := by sorry
