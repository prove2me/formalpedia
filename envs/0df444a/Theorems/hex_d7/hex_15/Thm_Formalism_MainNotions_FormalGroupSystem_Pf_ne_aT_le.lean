-- Prove2me | Theorems.hex_d7.hex_15.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_aT_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ne_aT_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:17.407063+00:00
-- url     : https://prove2.me/theorems/d7155fc6-08e5-47c5-9d73-fba355447ba3
-- title:
--   Pf: ne a T le
-- statement:
--   The Pf construction uses the ne a T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L107-L114

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ne_aT_le (t) : (L.aT t : ℝ) ≤ 2 * L.sc.a := by sorry
