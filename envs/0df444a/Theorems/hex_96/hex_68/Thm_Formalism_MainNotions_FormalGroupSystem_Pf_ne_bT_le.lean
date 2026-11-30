-- Prove2me | Theorems.hex_96.hex_68.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_bT_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ne_bT_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:25:41.021632+00:00
-- url     : https://prove2.me/theorems/9668efe7-0ee3-5ca9-af4d-dde30595a3a9
-- title:
--   Pf: ne b T le
-- statement:
--   The Pf construction uses the ne b T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L87-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L87-L105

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ne_bT_le (hS : Formalism.MainNotions.SizesAt L) (t) : (L.bT t : ℝ) ≤ 5 / 4 * L.sc.b' := by sorry
