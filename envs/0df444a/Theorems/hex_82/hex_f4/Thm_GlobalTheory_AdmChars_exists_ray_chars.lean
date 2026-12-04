-- Prove2me | Theorems.hex_82.hex_f4.Thm_GlobalTheory_AdmChars_exists_ray_chars
-- name    : GlobalTheory.AdmChars.exists_ray_chars
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:49:44.757741+00:00
-- url     : https://prove2.me/theorems/82f46dbd-0d29-538d-8ae7-e6b466e3122c
-- title:
--   Adm Chars: exists ray chars
-- statement:
--   The Adm Chars construction uses the exists ray chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L329-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L329-L387

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable (E Ω)

theorem GlobalTheory.AdmChars.exists_ray_chars (hArt : GlobalTheory.Published.RayCharacterArtin) {N : ℕ} (hN0 : N ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 E))) (hT : ∀ v ∈ T, (N : 𝓞 E) ∉ v.asIdeal) :
    ∃ (H : Subgroup (G E Ω)) (S : Finset (HeightOneSpectrum (𝓞 E))), IsOpen (H : Set (G E Ω)) ∧ H.Normal ∧
      (∀ v ∈ T, ∀ A : ValuationSubring Ω, IsPlaceOver A v → Ine (F := E) A ≤ H) ∧
      ∀ P, P ∉ S → ∀ A₀ : ValuationSubring Ω, IsPlaceOver A₀ P → Dec (F := E) A₀ ≤ H →
        ∃ χ : G E Ω →* Multiplicative (ZMod N), IsOpen (χ.ker : Set (G E Ω)) ∧
          (∀ v : HeightOneSpectrum (𝓞 E), (N : 𝓞 E) ∈ v.asIdeal → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
            ∀ σ ∈ Dec (F := E) A, χ σ = 1) ∧
          (∀ v, v ≠ P → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, χ σ = 1) ∧
          ∀ A : ValuationSubring Ω, IsPlaceOver A P → ∀ c, ∃ σ ∈ Ine (F := E) A, χ σ = c := by sorry
