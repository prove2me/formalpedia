-- Prove2me | Theorems.hex_b8.hex_b8.Thm_GlobalTheory_SplitCriterion_frob_fix_of_ncard_primes_eq_finrank
-- name    : GlobalTheory.SplitCriterion.frob_fix_of_ncard_primes_eq_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:55.427963+00:00
-- url     : https://prove2.me/theorems/b8b8f4e3-0b61-55ec-8416-a84c3ba14a77
-- title:
--   Split Criterion: frob fix of ncard primes eq finrank
-- statement:
--   The Split Criterion construction uses the frob fix of ncard primes eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FrobeniusFixesOfSplitsCompletelyIntermediate.lean#L12-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FrobeniusFixesOfSplitsCompletelyIntermediate.lean#L12-L78

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrobeniusFixesOfSplitsCompletelyIntermediate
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
open scoped Pointwise
open GlobalTheory GlobalTheory.SplitCriterion

theorem GlobalTheory.SplitCriterion.frob_fix_of_ncard_primes_eq_finrank (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N]
    [Algebra K N] [IsGalois K N] (M : IntermediateField K N) (𝔭 : HeightOneSpectrum (𝓞 K))
    (h : {Q : HeightOneSpectrum (𝓞 M) | Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal}.ncard
      = Module.finrank K M) (σ : N ≃ₐ[K] N) (hσ : GlobalTheory.NT.IsFrob N 𝔭 σ) : ∀ x ∈ M, σ x = x := by sorry
