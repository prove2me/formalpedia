-- Prove2me | Theorems.hex_7e.hex_ed.Thm_UpperTheory_KStar_Words_placeOf_eq_iff
-- name    : UpperTheory.KStar.Words.placeOf_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:43:57.56428+00:00
-- url     : https://prove2.me/theorems/7eed87da-32fe-5dc4-b157-f77ebc658e8e
-- title:
--   Words: place Of eq iff
-- statement:
--   The Words construction uses the place Of eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L48-L60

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

theorem UpperTheory.KStar.Words.placeOf_eq_iff (x y : φ.GG) : Frame.placeOf x = Frame.placeOf y ↔ x = y ∨ x = φ.cc * y := by sorry
