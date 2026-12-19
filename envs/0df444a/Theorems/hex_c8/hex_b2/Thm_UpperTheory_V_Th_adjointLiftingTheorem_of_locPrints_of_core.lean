-- Prove2me | Theorems.hex_c8.hex_b2.Thm_UpperTheory_V_Th_adjointLiftingTheorem_of_locPrints_of_core
-- name    : UpperTheory.V.Th.adjointLiftingTheorem_of_locPrints_of_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:59:36.375937+00:00
-- url     : https://prove2.me/theorems/c8b2cc5a-e4eb-53f1-b611-fd2729c53462
-- title:
--   Th: adjoint Lifting Theorem of loc Prints of core
-- statement:
--   The Th construction uses the adjoint Lifting Theorem of loc Prints of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/AdLOf.lean#L104-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/AdLOf.lean#L104-L150

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_65.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_AdLAbove
import Definitions.hex_1a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutomorphicPointGalois
import Definitions.hex_9b.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AdLOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.HV GlobalTheory.GalOfCusp UpperTheory.V.Th

theorem UpperTheory.V.Th.adjointLiftingTheorem_of_locPrints_of_core :
    Loc.LocalPublishedTheorems → _root_.UpperTheory.V.Th.DenseThresholdMainCase → _root_.UpperTheory.V.Th.AdjointLiftingTheorem := by sorry
