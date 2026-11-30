-- Prove2me | Theorems.hex_72.hex_b5.Thm_Formalism_MainNotions_flipTwoThree_jetInt_holds
-- name    : Formalism.MainNotions.flipTwoThree.jetInt_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:00.557988+00:00
-- url     : https://prove2.me/theorems/72b5250c-30ad-5793-a6f6-9ef440675bcd
-- title:
--   flip Two Three: jet Int holds
-- statement:
--   The flip Two Three construction uses the jet Int holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2868-L2869
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2868-L2869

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

theorem Formalism.MainNotions.flipTwoThree.jetInt_holds (D : Formalism.BasicNotions.D7) : JetInt D := by sorry
