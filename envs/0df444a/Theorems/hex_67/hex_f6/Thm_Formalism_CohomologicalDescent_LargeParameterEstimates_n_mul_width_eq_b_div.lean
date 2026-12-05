-- Prove2me | Theorems.hex_67.hex_f6.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_n_mul_width_eq_b_div
-- name    : Formalism.CohomologicalDescent.LargeParameterEstimates.n_mul_width_eq_b_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:11.11812+00:00
-- url     : https://prove2.me/theorems/67f6a493-9dda-5b33-a6a3-5c528ea7969e
-- title:
--   Large Parameter Estimates: n mul width eq b div
-- statement:
--   The Large Parameter Estimates construction uses the n mul width eq b div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LargeParameterEstimates.lean#L204-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LargeParameterEstimates.lean#L204-L213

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

theorem Formalism.CohomologicalDescent.LargeParameterEstimates.n_mul_width_eq_b_div {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A) (hB : Big P.L P.x X' A) :
    (P.n : ℝ) * P.w'' = P.b / X' := by sorry
