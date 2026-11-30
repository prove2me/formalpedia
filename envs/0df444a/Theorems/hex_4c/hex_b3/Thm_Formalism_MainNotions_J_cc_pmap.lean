-- Prove2me | Theorems.hex_4c.hex_b3.Thm_Formalism_MainNotions_J_cc_pmap
-- name    : Formalism.MainNotions.J.cc_pmap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:48:02.826322+00:00
-- url     : https://prove2.me/theorems/4cb33bab-3f3d-5f76-ab3d-ddac4d3098c8
-- title:
--   J: cc pmap
-- statement:
--   The J construction uses the cc pmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSp.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSp.lean#L32-L35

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

theorem Formalism.MainNotions.J.cc_pmap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {a : PowerSeries A}
    (ha : PowerSeries.constantCoeff a = 0) : PowerSeries.constantCoeff (PowerSeries.map f a) = 0 := by sorry
