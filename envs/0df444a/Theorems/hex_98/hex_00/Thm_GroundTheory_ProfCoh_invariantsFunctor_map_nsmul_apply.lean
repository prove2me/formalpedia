-- Prove2me | Theorems.hex_98.hex_00.Thm_GroundTheory_ProfCoh_invariantsFunctor_map_nsmul_apply
-- name    : GroundTheory.ProfCoh.invariantsFunctor_map_nsmul_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:17:41.201074+00:00
-- url     : https://prove2.me/theorems/98006315-7dd8-5a43-b0f5-b7d2d286ec0f
-- title:
--   Prof Coh: invariants Functor map nsmul apply
-- statement:
--   The Prof Coh construction uses the invariants Functor map nsmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L259-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L259-L266

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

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
  [IsSepClosed Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
  (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal)
omit [IsGalois F Ω] [IsSepClosed Ω] [NeZero n]

theorem GroundTheory.ProfCoh.invariantsFunctor_map_nsmul_apply
    (w : (galSUnits S (maxUnramifiedOutside F Ω S)).ρ.invariants) :
    ((Rep.invariantsFunctor (ULift.{u} ℤ) (galUnramifiedOutside F Ω S)).map
      (n • 𝟙 (galSUnits S (maxUnramifiedOutside F Ω S)))).hom w = n • w := by sorry
