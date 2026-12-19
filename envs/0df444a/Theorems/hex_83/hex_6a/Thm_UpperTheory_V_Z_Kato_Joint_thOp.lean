-- Prove2me | Theorems.hex_83.hex_6a.Thm_UpperTheory_V_Z_Kato_Joint_thOp
-- name    : UpperTheory.V.Z.Kato.Joint.thOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:40:35.048643+00:00
-- url     : https://prove2.me/theorems/836a3cd0-c717-5318-b4da-97785fe31553
-- title:
--   Joint: th Op
-- statement:
--   The Joint construction uses the th Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/CgAppr.lean#L120-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/CgAppr.lean#L120-L170

import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ChiQuadAlt
import Definitions.hex_bf.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalModPrimePowCommutesHeckeDiamondStatement
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Definitions.hex_57.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombinationStatement
import Definitions.hex_f4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeightStatement
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBSuccCoeffCongStatement
import Definitions.hex_41.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_CgAppr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois GlobalTheory.K4 GlobalTheory.LambdaValuationPowers
open scoped Matrix MatrixGroups TensorProduct
open UpperTheory.V.Z.Kato.Joint
open UpperTheory.V.Z.Kato.Joint.ThetaOperator

theorem UpperTheory.V.Z.Kato.Joint.thOp :
    UpperTheory.V.Z.Kato.Joint.ThOp := by sorry
