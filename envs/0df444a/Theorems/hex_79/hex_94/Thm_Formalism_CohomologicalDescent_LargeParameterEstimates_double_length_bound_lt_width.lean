-- Prove2me | Theorems.hex_79.hex_94.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_double_length_bound_lt_width
-- name    : Formalism.CohomologicalDescent.LargeParameterEstimates.double_length_bound_lt_width
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:07.846688+00:00
-- url     : https://prove2.me/theorems/7994f76a-e962-5a48-a3f8-315b81931a64
-- title:
--   Large Parameter Estimates: double length bound lt width
-- statement:
--   The Large Parameter Estimates construction uses the double length bound lt width property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LargeParameterEstimates.lean#L412-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LargeParameterEstimates.lean#L412-L425

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds

theorem Formalism.CohomologicalDescent.LargeParameterEstimates.double_length_bound_lt_width {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A)
    (hB : Big P.L P.x X' A) (hw45 : P.b ^ ((4 : ℝ) / 5) ≤ P.w'' / P.S)
    (hbig : 4 * A ^ 4 * P.x ^ 2 * P.L ^ 2 < P.b ^ ((4 : ℝ) / 5)) :
    2 * (2 * P.b / P.lstar + (P.t : ℝ)) < P.w'' := by sorry
