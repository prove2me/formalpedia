-- Prove2me | Theorems.hex_50.hex_99.Thm_UpperTheory_KStar_Words_placeOf_snd
-- name    : UpperTheory.KStar.Words.placeOf_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:55:19.972055+00:00
-- url     : https://prove2.me/theorems/5099618b-3e3d-45fa-a822-78beadd93d4f
-- title:
--   Words: place Of snd
-- statement:
--   The Words construction uses the place Of snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L41-L46

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Theorems.hex_50.hex_bd.Thm_Formalism_HC_Frame_placeOf_snd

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

theorem UpperTheory.KStar.Words.placeOf_snd (g : φ.GG) : (Frame.placeOf g).2 = g.2 := by sorry
