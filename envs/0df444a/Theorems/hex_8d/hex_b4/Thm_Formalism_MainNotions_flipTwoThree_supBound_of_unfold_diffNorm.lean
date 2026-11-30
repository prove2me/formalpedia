-- Prove2me | Theorems.hex_8d.hex_b4.Thm_Formalism_MainNotions_flipTwoThree_supBound_of_unfold_diffNorm
-- name    : Formalism.MainNotions.flipTwoThree.supBound_of_unfold_diffNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:06:43.210442+00:00
-- url     : https://prove2.me/theorems/8db434d1-276a-5678-960b-68e0e74556e1
-- title:
--   flip Two Three: sup Bound of unfold diff Norm
-- statement:
--   The flip Two Three construction uses the sup Bound of unfold diff Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1149-L1156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1149-L1156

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
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.supBound_of_unfold_diffNorm (D : D7) (hU : SupUnfold D) (hD : DiffNorm D) : ThetaSupremumBound D := by sorry
