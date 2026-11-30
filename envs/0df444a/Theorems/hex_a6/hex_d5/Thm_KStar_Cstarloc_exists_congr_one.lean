-- Prove2me | Theorems.hex_a6.hex_d5.Thm_KStar_Cstarloc_exists_congr_one
-- name    : KStar.Cstarloc.exists_congr_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:23.795231+00:00
-- url     : https://prove2.me/theorems/a6d5ef56-fc6c-5f54-aa66-91b3bbbc4503
-- title:
--   Cstarloc: exists congr one
-- statement:
--   The Cstarloc construction uses the exists congr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/Orthonormal.lean#L77-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/Orthonormal.lean#L77-L106

import Definitions.hex_2a.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_UnitVector
import Definitions.hex_81.hex_20.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_IsUnimodIffGram
import Definitions.hex_22.hex_a3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_Orthonormal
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

theorem KStar.Cstarloc.exists_congr_one [IsLocalRing R] (hR : UnramDatum R) {n : Type*} [Fintype n]
    [DecidableEq n] (G : Matrix n n R) (hG : G.IsHermitian) (hd : IsUnit G.det) :
    ∃ P : Matrix n n R, IsUnit P.det ∧ P * G * P.conjTranspose = 1 := by sorry
