-- Prove2me | Theorems.hex_99.hex_57.Thm_UpperTheory_V_Z_Kato_Joint_thLin
-- name    : UpperTheory.V.Z.Kato.Joint.thLin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:56:23.371486+00:00
-- url     : https://prove2.me/theorems/99571a45-1939-51bd-bc09-9a101ff87bc4
-- title:
--   Joint: th Lin
-- statement:
--   The Joint construction uses the th Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/SgDOneMem.lean#L105-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/SgDOneMem.lean#L105-L134

import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ChiQuadAlt
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Definitions.hex_57.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombinationStatement
import Definitions.hex_f4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeightStatement
import Definitions.hex_8a.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SgDOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Kato.Joint
open Formalism.ConjugateSelfDual GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois GlobalTheory.K4 GlobalTheory.LambdaValuationPowers
open scoped Matrix MatrixGroups TensorProduct
open UpperTheory.V.Z.Kato.Joint.ThetaLinearAlt

theorem UpperTheory.V.Z.Kato.Joint.thLin :
    UpperTheory.V.Z.Kato.Joint.ThLin := by sorry
