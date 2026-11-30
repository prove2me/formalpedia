-- Prove2me | Theorems.hex_84.hex_d8.Thm_Formalism_MainNotions_J_pmap_map
-- name    : Formalism.MainNotions.J.pmap_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:28.848633+00:00
-- url     : https://prove2.me/theorems/84d8da50-0d27-555a-bbf0-abdd7d56aa6e
-- title:
--   J: pmap map
-- statement:
--   The J construction uses the pmap map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSp.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSp.lean#L52-L55

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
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
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
variable (p : ℕ) [Fact p.Prime]

theorem Formalism.MainNotions.J.pmap_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (g : B →+* C) (f : A →+* B) (a : PowerSeries A) :
    PowerSeries.map g (PowerSeries.map f a) = PowerSeries.map (g.comp f) a := by sorry
