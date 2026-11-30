-- Prove2me | Theorems.hex_c1.hex_9d.Thm_P2M_Formalism_ExponentWindows_coprimeRat__pow_right_d453135298b0
-- name    : P2M_Formalism_ExponentWindows_coprimeRat__pow_right_d453135298b0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:16:51.473485+00:00
-- url     : https://prove2.me/theorems/c19d0bf3-8e94-435a-a96d-bc1fa5e3f2ac
-- title:
--   P2 M Formalism Exponent Windows coprime Rat  pow right d453135298b0: P2 M Formalism Exponent Windows coprime Rat  pow right d453135298b0
-- statement:
--   The P2 M Formalism Exponent Windows coprime Rat  pow right d453135298b0 construction uses the P2 M Formalism Exponent Windows coprime Rat  pow right d453135298b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L72-L78

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]

theorem P2M_Formalism_ExponentWindows_coprimeRat__pow_right_d453135298b0 (ϖ : O) (P Q : PowerSeries O) (h : CoprimeRat ϖ P Q) (n : ℕ) :
    CoprimeRat ϖ P (Q ^ n) := by sorry

alias «Formalism».«ExponentWindows».«coprimeRat₂_pow_right» := P2M_Formalism_ExponentWindows_coprimeRat__pow_right_d453135298b0
