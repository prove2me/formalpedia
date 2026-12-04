-- Prove2me | Theorems.hex_d7.hex_3b.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_ringOfIntegersComplexConj_algebraMap
-- name    : PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm.ringOfIntegersComplexConj_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:02:55.80348+00:00
-- url     : https://prove2.me/theorems/d73b016b-afe9-54c7-b40b-fe590a28c242
-- title:
--   Conjugate Place Norm: ring Of Integers Complex Conj algebra Map
-- statement:
--   The Conjugate Place Norm construction uses the ring Of Integers Complex Conj algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/ConjugatePlaceNorm.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/ConjugatePlaceNorm.lean#L43-L50

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm.ringOfIntegersComplexConj_algebraMap {E M : Type} [Field E] [NumberField E] [IsCMField E] [Field M]
    [NumberField M] [IsCMField M] [Algebra E M] (x : 𝓞 E) :
    IsCMField.ringOfIntegersComplexConj M (algebraMap (𝓞 E) (𝓞 M) x) =
      algebraMap (𝓞 E) (𝓞 M) (IsCMField.ringOfIntegersComplexConj E x) := by sorry
