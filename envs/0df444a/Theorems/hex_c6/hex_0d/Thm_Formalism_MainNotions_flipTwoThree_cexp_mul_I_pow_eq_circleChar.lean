-- Prove2me | Theorems.hex_c6.hex_0d.Thm_Formalism_MainNotions_flipTwoThree_cexp_mul_I_pow_eq_circleChar
-- name    : Formalism.MainNotions.flipTwoThree.cexp_mul_I_pow_eq_circleChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:34.862527+00:00
-- url     : https://prove2.me/theorems/c60d2394-aa23-505f-9acd-9d9a1183415c
-- title:
--   flip Two Three: cexp mul I pow eq circle Char
-- statement:
--   The flip Two Three construction uses the cexp mul I pow eq circle Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2663-L2668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2663-L2668

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open MeasureTheory Complex

theorem Formalism.MainNotions.flipTwoThree.cexp_mul_I_pow_eq_circleChar (n : ℕ) (t : ℝ) : cexp ((t : ℂ) * I) ^ n = E1 n t := by sorry
