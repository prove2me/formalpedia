-- Prove2me | Theorems.hex_ce.hex_fa.Thm_Formalism_MainNotions_AuxBlock8_Pf_max_add_min_eq
-- name    : Formalism.MainNotions.AuxBlock8.Pf.max_add_min_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:28.961048+00:00
-- url     : https://prove2.me/theorems/cefa52a1-31e4-5b28-853e-b01a881d6d45
-- title:
--   Pf: max add min eq
-- statement:
--   The Pf construction uses the max add min eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/TsumTruncatedShiftLe.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/TsumTruncatedShiftLe.lean#L64-L67

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf

theorem Formalism.MainNotions.AuxBlock8.Pf.max_add_min_eq (u w : ℝ) : max 0 (u - w) + min u w = u := by sorry
