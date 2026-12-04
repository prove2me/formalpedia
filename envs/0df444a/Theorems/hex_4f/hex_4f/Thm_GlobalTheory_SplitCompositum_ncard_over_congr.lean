-- Prove2me | Theorems.hex_4f.hex_4f.Thm_GlobalTheory_SplitCompositum_ncard_over_congr
-- name    : GlobalTheory.SplitCompositum.ncard_over_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:45:08.92633+00:00
-- url     : https://prove2.me/theorems/4f4f7e9e-22f6-58e8-b132-b1db12afff1c
-- title:
--   Split Compositum: ncard over congr
-- statement:
--   The Split Compositum construction uses the ncard over congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CompleteSplittingCompositumDegreeOnePrime.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CompleteSplittingCompositumDegreeOnePrime.lean#L14-L55

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixes
import Definitions.hex_9f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrobeniusFixesOfSplitsCompletelyIntermediateStatement
import Definitions.hex_fd.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompleteSplittingCompositumDegreeOnePrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.SplitCompositum

theorem GlobalTheory.SplitCompositum.ncard_over_congr {K M M' : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra K M] [Algebra K M'] (e : M ≃ₐ[K] M') (𝔭 : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 M') | Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M')) = 𝔭.asIdeal}.ncard =
      {Q : HeightOneSpectrum (𝓞 M) | Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal}.ncard := by sorry
