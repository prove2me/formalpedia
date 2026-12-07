-- Prove2me | Theorems.hex_b7.hex_c3.Thm_UpperTheory_V_CF_rayPrime
-- name    : UpperTheory.V.CF.rayPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:58.346477+00:00
-- url     : https://prove2.me/theorems/b7c3b8ab-a9cb-58be-991a-2d5d19aaf86a
-- title:
--   CF: ray Prime
-- statement:
--   The CF construction uses the ray Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/RayPrime.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/RayPrime.lean#L13-L41

import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_b4.hex_b9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CycInertia
import Definitions.hex_09.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RayPrimeSpan
import Definitions.hex_96.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_RayPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField UpperTheory.V.Kum UpperTheory.V.CF
open scoped Pointwise

theorem UpperTheory.V.CF.rayPrime :
    ∀ (𝔪 : GroundTheory.Global.Modulus ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (p : ℕ), p.Prime → (p : 𝓞 ℚ) ∈ v.asIdeal → p ≡ 1 [MOD Ideal.absNorm 𝔪.ideal] → ∃ hv : ¬ v.asIdeal ∣ 𝔪.ideal, 𝔪.primeClass hv = 1 := by sorry
