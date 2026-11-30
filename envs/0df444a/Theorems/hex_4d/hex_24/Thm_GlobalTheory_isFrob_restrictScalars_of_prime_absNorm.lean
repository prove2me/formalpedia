-- Prove2me | Theorems.hex_4d.hex_24.Thm_GlobalTheory_isFrob_restrictScalars_of_prime_absNorm
-- name    : GlobalTheory.isFrob_restrictScalars_of_prime_absNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:57:05.748795+00:00
-- url     : https://prove2.me/theorems/4d24ecd6-4054-4854-bcbb-beb299154361
-- title:
--   Global Theory: is Frob restrict Scalars of prime abs Norm
-- statement:
--   The Global Theory construction uses the is Frob restrict Scalars of prime abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFrobRestrictScalarsOfPrimeAbsNorm.lean#L9-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFrobRestrictScalarsOfPrimeAbsNorm.lean#L9-L36

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFrobRestrictScalarsOfPrimeAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open Pointwise
open GlobalTheory

theorem GlobalTheory.isFrob_restrictScalars_of_prime_absNorm :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
      (Z : IntermediateField F Ω) [NumberField Z] (w : HeightOneSpectrum (𝓞 Z))
      (v : HeightOneSpectrum (𝓞 F)), w.asIdeal.LiesOver v.asIdeal →
      (Ideal.absNorm w.asIdeal).Prime → ∀ B : ValuationSubring Ω, IsPlaceOver (F := Z) B w →
      ∀ σ : G Z Ω, IsFrob B (normV w) σ →
        Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal ∧ IsPlaceOver (F := F) B v ∧
          IsFrob (F := F) B (normV v) (σ.restrictScalars F) := by sorry
