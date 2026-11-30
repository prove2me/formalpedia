-- Prove2me | Theorems.hex_81.hex_b1.Thm_Formalism_BasicNotions_intCast_dvd_of_dvd_integers
-- name    : Formalism.BasicNotions.intCast_dvd_of_dvd_integers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:09.141112+00:00
-- url     : https://prove2.me/theorems/81b171b0-77ca-59c8-9079-b80eac4ddc02
-- title:
--   Basic Notions: int Cast dvd of dvd integers
-- statement:
--   The Basic Notions construction uses the int Cast dvd of dvd integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/IntCastDvdOfDvdIntegers.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/IntCastDvdOfDvdIntegers.lean#L9-L17

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField

theorem Formalism.BasicNotions.intCast_dvd_of_dvd_integers (E : Type) [Field E] [NumberField E] (a b : ℤ)
    (h : (b : 𝓞 E) ∣ (a : 𝓞 E)) : b ∣ a := by sorry
