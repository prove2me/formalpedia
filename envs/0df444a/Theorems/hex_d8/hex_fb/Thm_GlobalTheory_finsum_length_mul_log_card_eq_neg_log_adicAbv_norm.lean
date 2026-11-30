-- Prove2me | Theorems.hex_d8.hex_fb.Thm_GlobalTheory_finsum_length_mul_log_card_eq_neg_log_adicAbv_norm
-- name    : GlobalTheory.finsum_length_mul_log_card_eq_neg_log_adicAbv_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:15:22.260146+00:00
-- url     : https://prove2.me/theorems/d8fbd35e-a619-57e3-8a8c-20b022b4217d
-- title:
--   Global Theory: finsum length mul log card eq neg log adic Abv norm
-- statement:
--   The Global Theory construction uses the finsum length mul log card eq neg log adic Abv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L204-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L204-L311

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open OrderNorm

theorem GlobalTheory.finsum_length_mul_log_card_eq_neg_log_adicAbv_norm (F : Type) [Field F] [NumberField F]
    (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra (𝓞 F) R] [Module.Finite (𝓞 F) R]
    [Algebra R K] [IsFractionRing R K] [Algebra F K] [IsScalarTower (𝓞 F) R K]
    (S : PrimeSpectrum R → Type) [∀ m, CommRing (S m)] [∀ m, IsLocalRing (S m)]
    [∀ m, Algebra R (S m)] [∀ m : PrimeSpectrum R, IsLocalization.AtPrime (S m) m.asIdeal]
    (v : HeightOneSpectrum (𝓞 F)) (t : R) (ht : t ≠ 0) :
    ∑ᶠ (m : PrimeSpectrum R) (_ : m.asIdeal.comap (algebraMap (𝓞 F) R) = v.asIdeal),
      ((Module.length (S m) (S m ⧸ Ideal.span {algebraMap R (S m) t})).toNat : ℝ) *
        Real.log (Nat.card (IsLocalRing.ResidueField (S m))) =
      -Real.log (NumberField.HeightOneSpectrum.adicAbv F v
        (Algebra.norm F (algebraMap R K t))) := by sorry
