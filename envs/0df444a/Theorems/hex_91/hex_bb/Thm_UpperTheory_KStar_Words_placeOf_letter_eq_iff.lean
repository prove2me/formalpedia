-- Prove2me | Theorems.hex_91.hex_bb.Thm_UpperTheory_KStar_Words_placeOf_letter_eq_iff
-- name    : UpperTheory.KStar.Words.placeOf_letter_eq_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:08.919196+00:00
-- url     : https://prove2.me/theorems/91bb0ea6-398c-419e-8363-d4e912a7ba41
-- title:
--   Words: place Of letter eq iff
-- statement:
--   The Words construction uses the place Of letter eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L62-L64

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Words
open Formalism.HC Formalism.FrobeniusOrbits
variable {φ : Frame}

theorem UpperTheory.KStar.Words.placeOf_letter_eq_iff (τ g : φ.GG) (a b : ℕ) :
    Frame.placeOf (τ * g ^ a) = Frame.placeOf (τ * g ^ b) ↔ g ^ a = g ^ b ∨ g ^ a = φ.cc * g ^ b := by sorry
