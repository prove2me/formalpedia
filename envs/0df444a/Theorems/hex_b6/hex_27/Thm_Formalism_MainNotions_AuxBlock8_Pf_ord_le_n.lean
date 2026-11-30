-- Prove2me | Theorems.hex_b6.hex_27.Thm_Formalism_MainNotions_AuxBlock8_Pf_ord_le_n
-- name    : Formalism.MainNotions.AuxBlock8.Pf.ord_le_n
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:09:36.182056+00:00
-- url     : https://prove2.me/theorems/b6274155-1b45-56d0-aa8b-d54eb408cb62
-- title:
--   Pf: ord le n
-- statement:
--   The Pf construction uses the ord le n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L410-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L410-L412

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf

theorem Formalism.MainNotions.AuxBlock8.Pf.ord_le_n (D : D7) (h : HH D) : addOrderOf h ≤ D.R.n := by sorry
