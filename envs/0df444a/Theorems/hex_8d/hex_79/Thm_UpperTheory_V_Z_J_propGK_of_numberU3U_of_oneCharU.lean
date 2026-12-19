-- Prove2me | Theorems.hex_8d.hex_79.Thm_UpperTheory_V_Z_J_propGK_of_numberU3U_of_oneCharU
-- name    : UpperTheory.V.Z.J.propGK_of_numberU3U_of_oneCharU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T03:44:41.013988+00:00
-- url     : https://prove2.me/theorems/8d79fc4c-51c7-5922-8c31-b1a69bce314e
-- title:
--   J: prop GK of number U3 U of one Char U
-- statement:
--   The J construction uses the prop GK of number U3 U of one Char U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/FPropGKU.lean#L110-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/FPropGKU.lean#L110-L172

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_PropGKU
import Definitions.hex_bd.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_NumberU3US
import Definitions.hex_f2.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_FPropGKU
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Z.J

theorem UpperTheory.V.Z.J.propGK_of_numberU3U_of_oneCharU :
    _root_.UpperTheory.V.Z.J.NumberU3U_s → _root_.UpperTheory.V.Z.J.OneCharU_s → PropGK := by sorry
