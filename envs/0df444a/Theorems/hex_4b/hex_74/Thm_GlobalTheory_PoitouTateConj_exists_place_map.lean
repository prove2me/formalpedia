-- Prove2me | Theorems.hex_4b.hex_74.Thm_GlobalTheory_PoitouTateConj_exists_place_map
-- name    : GlobalTheory.PoitouTateConj.exists_place_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:55:24.596935+00:00
-- url     : https://prove2.me/theorems/4b74246d-703d-4a4b-bb19-b8e6796455ea
-- title:
--   Poitou Tate Conj: exists place map
-- statement:
--   The Poitou Tate Conj construction uses the exists place map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PoitouTateDualityOfNormalised.lean#L107-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PoitouTateDualityOfNormalised.lean#L107-L132

import Mathlib
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Definitions.hex_1b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PoitouTateDualityOfNormalised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Pointwise
open GlobalTheory GlobalTheory.PoitouTateConj
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable (σ : Ω ≃+* Ω) (τ : F ≃+* F) (hστ : ∀ x, σ (algebraMap F Ω x) = algebraMap F Ω (τ x))
  {A A' : ValuationSubring Ω} (hA : ∀ x, σ x ∈ A' ↔ x ∈ A)
include hA
omit hA
include hA hστ

theorem GlobalTheory.PoitouTateConj.exists_place_map {v : HeightOneSpectrum (𝓞 F)} (hAv : IsPlaceOver A v) :
    ∃ v' : HeightOneSpectrum (𝓞 F), IsPlaceOver A' v' ∧ normV v' = normV v ∧
      ∀ ϖ : 𝓞 F, ϖ ∈ v.asIdeal → ϖ ∉ v.asIdeal ^ 2 → ∃ ϖ' : 𝓞 F, ϖ' ∈ v'.asIdeal ∧
        ϖ' ∉ v'.asIdeal ^ 2 ∧ algebraMap F Ω (ϖ' : F) = σ (algebraMap F Ω (ϖ : F)) := by sorry
