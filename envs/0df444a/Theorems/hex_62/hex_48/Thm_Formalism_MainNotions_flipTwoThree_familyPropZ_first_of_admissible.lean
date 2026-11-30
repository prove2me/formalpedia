-- Prove2me | Theorems.hex_62.hex_48.Thm_Formalism_MainNotions_flipTwoThree_familyPropZ_first_of_admissible
-- name    : Formalism.MainNotions.flipTwoThree.familyPropZ_first_of_admissible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:04:03.068527+00:00
-- url     : https://prove2.me/theorems/62480abe-781b-5b51-acf5-5ed623b22a46
-- title:
--   flip Two Three: family Prop Z first of admissible
-- statement:
--   The flip Two Three construction uses the family Prop Z first of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1006-L1019
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1006-L1019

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

theorem Formalism.MainNotions.flipTwoThree.familyPropZ_first_of_admissible {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h1 : admF1 Fm) (h2 : admF2 Fm) (hZ : ConclusionF2 Fm) (hP : FamilyProjectionEstimate Fm) :
    FamilyEstimateFour Fm := by sorry
