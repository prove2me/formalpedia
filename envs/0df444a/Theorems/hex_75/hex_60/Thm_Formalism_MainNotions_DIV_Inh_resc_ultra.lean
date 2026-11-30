-- Prove2me | Theorems.hex_75.hex_60.Thm_Formalism_MainNotions_DIV_Inh_resc_ultra
-- name    : Formalism.MainNotions.DIV.Inh.resc_ultra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:21.486198+00:00
-- url     : https://prove2.me/theorems/7560b367-3737-590b-99b1-5d3cfb969974
-- title:
--   Inh: resc ultra
-- statement:
--   The Inh construction uses the resc ultra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L44-L53

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
variable (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) (hs : 0 < s)

theorem Formalism.MainNotions.DIV.Inh.resc_ultra : IsUltrametricDist (WithAbs (rescAbs K s hs)) := by sorry
