-- Prove2me | Theorems.hex_5c.hex_84.Thm_GroundTheory_ProfCoh_h1SUnitsToSPic_invariantsToH1
-- name    : GroundTheory.ProfCoh.h1SUnitsToSPic_invariantsToH1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:17:41.276479+00:00
-- url     : https://prove2.me/theorems/5c844a76-e829-5207-a5e2-92d035932708
-- title:
--   Prof Coh: h1 SUnits To SPic invariants To H1
-- statement:
--   The Prof Coh construction uses the h1 SUnits To SPic invariants To H1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L189-L196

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

theorem GroundTheory.ProfCoh.h1SUnitsToSPic_invariantsToH1 (q : (galUnitsModSUnits F Ω S).ρ.invariants) :
    h1SUnitsToSPic S (invariantsToH1 S q) = invariantsToSPic S q := by sorry
