-- Prove2me | Theorems.hex_9a.hex_8a.Thm_Formalism_MainNotions_AuxBlock8_Pf_card_TT_le_f
-- name    : Formalism.MainNotions.AuxBlock8.Pf.card_TT_le_f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:00:55.693418+00:00
-- url     : https://prove2.me/theorems/9a8a5cd5-127f-4bf8-8080-81d0fd793509
-- title:
--   Pf: card TT le f
-- statement:
--   The Pf construction uses the card TT le f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L282-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L282-L287

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.card_TT_le_f (D : D7) : (D.host.TT.card : ℝ) ≤ (D.R.f : ℝ) := by sorry
