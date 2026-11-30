-- Prove2me | Theorems.hex_a4.hex_e6.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_B_first_count_le_log
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.B.first_count_le_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:45:43.211954+00:00
-- url     : https://prove2.me/theorems/a4e6cfd3-6ce8-5738-aa36-e45861401e62
-- title:
--   B: first count le log
-- statement:
--   The B construction uses the first count le log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNumB.lean#L54-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNumB.lean#L54-L96

import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB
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
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St Formalism.MainNotions.AuxBlock8.Pf.St.B

theorem Formalism.MainNotions.AuxBlock8.Pf.St.B.first_count_le_log (s : Scale) (hx : Real.exp 1 ≤ s.x) : (N1 s : ℝ) ≤ cNE s.eps * Real.log s.x := by sorry
