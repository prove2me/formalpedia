-- Prove2me | Theorems.hex_b1.hex_c2.Thm_GlobalTheory_Bauer_finrank_le_one_of_generate
-- name    : GlobalTheory.Bauer.finrank_le_one_of_generate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:28:56.30238+00:00
-- url     : https://prove2.me/theorems/b1c27232-6271-53c6-bae9-bfbe123b488c
-- title:
--   Bauer: finrank le one of generate
-- statement:
--   The Bauer construction uses the finrank le one of generate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L222-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L222-L286

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer

theorem GlobalTheory.Bauer.finrank_le_one_of_generate (K R M T : Type) [Field K] [NumberField K] [Field R]
    [NumberField R] [Field M] [NumberField M] [Field T] [NumberField T] [Algebra K R] [Algebra K M]
    [Algebra K T] [Algebra R T] [Algebra M T] [IsScalarTower K R T] [IsScalarTower K M T]
    [IsGalois K R]
    (hgen : ∀ (N : Type) [Field N] [Algebra K N] (φ ψ : T →ₐ[K] N),
      (∀ x : R, φ (algebraMap R T x) = ψ (algebraMap R T x)) →
      (∀ x : M, φ (algebraMap M T x) = ψ (algebraMap M T x)) → φ = ψ)
    (F : Set (HeightOneSpectrum (𝓞 K))) (hF : F.Finite)
    (h : ∀ p : HeightOneSpectrum (𝓞 K), p ∉ F → (Ideal.absNorm p.asIdeal).Prime →
      (p.asIdeal.primesOver (𝓞 R)).ncard = Module.finrank K R →
      (p.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M) :
    Module.finrank R T ≤ 1 := by sorry
