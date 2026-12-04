-- Prove2me | Theorems.hex_c5.hex_cc.Thm_GroundTheory_ProfCoh_exists_h1SUnitsToSPic_eq
-- name    : GroundTheory.ProfCoh.exists_h1SUnitsToSPic_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:18:03.055537+00:00
-- url     : https://prove2.me/theorems/c5ccc1a7-9747-5656-ae30-03e06de2ed2a
-- title:
--   Prof Coh: exists h1 SUnits To SPic eq
-- statement:
--   The Prof Coh construction uses the exists h1 SUnits To SPic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L220-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L220-L228

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsSepClosed Ω]

theorem GroundTheory.ProfCoh.exists_h1SUnitsToSPic_eq {N : ℕ} (hN : N ≠ 0)
    (hNS : ∀ v ∉ S, ((N : ℕ) : 𝓞 F) ∉ v.asIdeal) (c : sPic S) (hc : N • c = 0) :
    ∃ h, h1SUnitsToSPic (Ω := Ω) S h = c := by sorry
