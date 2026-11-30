-- Prove2me | Theorems.hex_d9.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_generated_weight_lemma_char_zero
-- name    : Formalism.MainNotions.G.GLWeightTheory.generated_weight_lemma_char_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:14.848776+00:00
-- url     : https://prove2.me/theorems/d9884288-0ecb-5a26-b6b5-946ec9de0a8f
-- title:
--   GLWeight Theory: generated weight lemma char zero
-- statement:
--   The GLWeight Theory construction uses the generated weight lemma char zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L268-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L268-L286

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.generated_weight_lemma_char_zero (D : Formalism.BasicNotions.D7) (hV1 : ValuationsAdditive D) (hCR : StableSubspaceCompleteReducibility) (hHW : HighestWeightModuleWeightBounds) (hRel : PolynomialOperatorsGLRelations) (hWt : MonomialsAreWeightVectors)
    (hFin : PolynomialLocallyFinite) (hDP : DividedPowerFormulaCharZero) (hBin : BinomialFormulaCharZero) : ShaLengthVersionTwo D := by sorry
