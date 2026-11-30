-- Prove2me | Theorems.hex_c4.hex_53.Thm_Formalism_MainNotions_DIV_Inh_resc_dist
-- name    : Formalism.MainNotions.DIV.Inh.resc_dist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:54.186669+00:00
-- url     : https://prove2.me/theorems/c453112f-fb32-5b56-bda0-b3e2385baa22
-- title:
--   Inh: resc dist
-- statement:
--   The Inh construction uses the resc dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L41-L42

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

theorem Formalism.MainNotions.DIV.Inh.resc_dist (x y : WithAbs (rescAbs K s hs)) : dist x y = ‖x.ofAbs - y.ofAbs‖ ^ s := by sorry
