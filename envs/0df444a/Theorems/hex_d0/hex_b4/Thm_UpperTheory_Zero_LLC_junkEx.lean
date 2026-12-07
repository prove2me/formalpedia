-- Prove2me | Theorems.hex_d0.hex_b4.Thm_UpperTheory_Zero_LLC_junkEx
-- name    : UpperTheory.Zero.LLC.junkEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:28:10.224111+00:00
-- url     : https://prove2.me/theorems/d0b4471e-ead7-52d8-ab73-2c3a76e19911
-- title:
--   LLC: junk Ex
-- statement:
--   The LLC construction uses the junk Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/JunkEx.lean#L257-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/JunkEx.lean#L257-L262

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_61.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_ArtEx
import Definitions.hex_ce.hex_65.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsUnitResidueLogarithmOfRootsOfUnity
import Definitions.hex_e3.hex_f8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAdicCompletionRingEquivExtendingOfStable
import Definitions.hex_11.hex_61.Def_Development_AutomorphicArithmetic_WhittakerHecke_CardResidueFieldAdicCompletionIntegersEqAbsNorm
import Definitions.hex_6c.hex_0f.Def_Development_AutomorphicArithmetic_WhittakerHecke_ContinuousInertiaRestrictionOfCompat
import Definitions.hex_a6.hex_52.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsNumberFieldExtensionPlaceFrobeniusDegree
import Definitions.hex_e3.hex_ae.Def_Development_AutomorphicArithmetic_WhittakerHecke_TameInertiaCharacterFrobeniusConjEqPow
import Definitions.hex_24.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
import Definitions.hex_fb.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalRes
import Definitions.hex_9a.hex_6c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzApprox
import Definitions.hex_51.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinMapUniqueTransportPlaceIso
import Definitions.hex_bd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLMemWeil
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionUnramifiedAtOnePlace
import Definitions.hex_ec.hex_22.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_JunkEx
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.Zero.LLC.junkEx :
    UpperTheory.Zero.LLC.JunkEx := by sorry
