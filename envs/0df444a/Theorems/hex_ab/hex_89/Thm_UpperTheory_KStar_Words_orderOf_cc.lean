-- Prove2me | Theorems.hex_ab.hex_89.Thm_UpperTheory_KStar_Words_orderOf_cc
-- name    : UpperTheory.KStar.Words.orderOf_cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:16.457294+00:00
-- url     : https://prove2.me/theorems/ab8964c3-a284-5cd2-91c3-d4ccd66d6473
-- title:
--   Words: order Of cc
-- statement:
--   The Words construction uses the order Of cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L21-L21

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Theorems.hex_be.hex_41.Thm_Formalism_HC_Frame_orderOf_cc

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

theorem UpperTheory.KStar.Words.orderOf_cc : orderOf φ.cc = 2 := by sorry
