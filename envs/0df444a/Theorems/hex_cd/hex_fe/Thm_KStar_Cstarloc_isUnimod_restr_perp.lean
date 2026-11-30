-- Prove2me | Theorems.hex_cd.hex_fe.Thm_KStar_Cstarloc_isUnimod_restr_perp
-- name    : KStar.Cstarloc.isUnimod_restr_perp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:48:25.957894+00:00
-- url     : https://prove2.me/theorems/cdfef7b6-81ea-5b1d-ad96-6742e645def6
-- title:
--   Cstarloc: is Unimod restr perp
-- statement:
--   The Cstarloc construction uses the is Unimod restr perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/UnitVector.lean#L53-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/UnitVector.lean#L53-L88

import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
import Definitions.hex_2a.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_UnitVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem KStar.Cstarloc.isUnimod_restr_perp (h : Sesq R M) (hh : IsHerm h) (hu : IsUnimod h) (x : M)
    (hx : h x x = 1) : IsUnimod (restr h (perp h x)) := by sorry
