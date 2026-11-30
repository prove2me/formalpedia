-- Prove2me | Theorems.hex_d4.hex_c6.Thm_Formalism_MainNotions_flipTwoThree_re_conj_le
-- name    : Formalism.MainNotions.flipTwoThree.re_conj_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:07:46.018533+00:00
-- url     : https://prove2.me/theorems/d4c63e6c-81ee-5492-92ec-36e8781688e2
-- title:
--   flip Two Three: re conj le
-- statement:
--   The flip Two Three construction uses the re conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2774-L2777
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2774-L2777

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

theorem Formalism.MainNotions.flipTwoThree.re_conj_le (φ p : ℂ) : ((starRingEnd ℂ) p * (2 * φ - p)).re ≤ ‖φ‖ ^ 2 := by sorry
