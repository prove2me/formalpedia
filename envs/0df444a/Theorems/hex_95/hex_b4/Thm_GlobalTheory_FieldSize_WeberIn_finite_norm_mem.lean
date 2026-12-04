-- Prove2me | Theorems.hex_95.hex_b4.Thm_GlobalTheory_FieldSize_WeberIn_finite_norm_mem
-- name    : GlobalTheory.FieldSize.WeberIn.finite_norm_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:07:39.243723+00:00
-- url     : https://prove2.me/theorems/95b4150c-5f60-5c86-80eb-0dd2cd9baec4
-- title:
--   Weber In: finite norm mem
-- statement:
--   The Weber In construction uses the finite norm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberInvariantTorsionValuesSubsetOfContainsRayFi.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberInvariantTorsionValuesSubsetOfContainsRayFi.lean#L25-L34

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_17.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrincipalRayPrimesSplitCompletelyWeberValuesStatement
import Definitions.hex_25.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompleteSplittingCompositumDegreeOnePrimeStatement
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_26.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetOfContainsRayFi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.WeberIn

theorem GlobalTheory.FieldSize.WeberIn.finite_norm_mem {K : Type} [Field K] [NumberField K] (S : Finset ℕ) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | Ideal.absNorm 𝔭.asIdeal ∈ S}.Finite := by sorry
