-- Prove2me | Theorems.hex_4e.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_familySlopeMax_of_open
-- name    : Formalism.MainNotions.flipTwoThree.familySlopeMax_of_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:21:28.572054+00:00
-- url     : https://prove2.me/theorems/4e8a711b-1ddd-4fec-93a6-3964adcf4121
-- title:
--   flip Two Three: family Slope Max of open
-- statement:
--   The flip Two Three construction uses the family Slope Max of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1747-L1752
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1747-L1752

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
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)

theorem Formalism.MainNotions.flipTwoThree.familySlopeMax_of_open {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C5 : ℝ) (h : FamilySlopeMaxOpenPart Fm C5) : ConclusionF6 Fm := by sorry
