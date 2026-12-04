-- Prove2me | Theorems.hex_63.hex_8b.Thm_P2M_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_normV_eq_absNorm__8ce1affb834d
-- name    : P2M_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_normV_eq_absNorm__8ce1affb834d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:03:04.373929+00:00
-- url     : https://prove2.me/theorems/638bc524-b4f1-5f3b-99c3-fb18c3a9a499
-- title:
--   P2 M Positivity Theory Pf1 CLGD K Conjugate Place Norm norm V eq abs Norm  8ce1affb834d: P2 M Positivity Theory Pf1 CLGD K Conjugate Place Norm norm V eq abs Norm  8ce1affb834d
-- statement:
--   The P2 M Positivity Theory Pf1 CLGD K Conjugate Place Norm norm V eq abs Norm  8ce1affb834d construction uses the P2 M Positivity Theory Pf1 CLGD K Conjugate Place Norm norm V eq abs Norm  8ce1affb834d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/ConjugatePlaceNorm.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/ConjugatePlaceNorm.lean#L59-L61

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm

theorem P2M_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_normV_eq_absNorm__8ce1affb834d {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    normV w = Ideal.absNorm w.asIdeal := by sorry

alias «PositivityTheory».«Pf1».«CLGD».«K».«ConjugatePlaceNorm».«normV_eq_absNorm'» := P2M_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_normV_eq_absNorm__8ce1affb834d
