-- Prove2me | Theorems.hex_53.hex_71.Thm_P2M_Formalism_ExponentWindows_coprimeRat__mul_right_96476ee376b5
-- name    : P2M_Formalism_ExponentWindows_coprimeRat__mul_right_96476ee376b5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:33:00.378121+00:00
-- url     : https://prove2.me/theorems/53714d0c-c640-57e4-857b-2222b2febbb6
-- title:
--   P2 M Formalism Exponent Windows coprime Rat  mul right 96476ee376b5: P2 M Formalism Exponent Windows coprime Rat  mul right 96476ee376b5
-- statement:
--   The P2 M Formalism Exponent Windows coprime Rat  mul right 96476ee376b5 construction uses the P2 M Formalism Exponent Windows coprime Rat  mul right 96476ee376b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L53-L59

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

theorem P2M_Formalism_ExponentWindows_coprimeRat__mul_right_96476ee376b5 (ϖ : O) (P Q Q' : PowerSeries O) (h : CoprimeRat ϖ P Q)
    (h' : CoprimeRat ϖ P Q') : CoprimeRat ϖ P (Q * Q') := by sorry

alias «Formalism».«ExponentWindows».«coprimeRat₂_mul_right» := P2M_Formalism_ExponentWindows_coprimeRat__mul_right_96476ee376b5
