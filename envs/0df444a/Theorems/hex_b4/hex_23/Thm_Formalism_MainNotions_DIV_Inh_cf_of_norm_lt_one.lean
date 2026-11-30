-- Prove2me | Theorems.hex_b4.hex_23.Thm_Formalism_MainNotions_DIV_Inh_cf_of_norm_lt_one
-- name    : Formalism.MainNotions.DIV.Inh.cf_of_norm_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:18:27.98044+00:00
-- url     : https://prove2.me/theorems/b423e90c-f68b-5fd7-9cbc-ab83c140f4ab
-- title:
--   Inh: cf of norm lt one
-- statement:
--   The Inh construction uses the cf of norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L80-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L80-L117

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

theorem Formalism.MainNotions.DIV.Inh.cf_of_norm_lt_one (K : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K]
    [CharZero K] (p : ℕ) (hp : 2 ≤ p) (h1 : ‖(p : K)‖ < 1) : Nonempty (CF p) := by sorry
