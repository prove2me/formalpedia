-- Prove2me | Theorems.hex_ad.hex_78.Thm_Formalism_MainNotions_TwistedPlaces_lStar_mul_Den
-- name    : Formalism.MainNotions.TwistedPlaces.lStar_mul_Den
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:39:41.208154+00:00
-- url     : https://prove2.me/theorems/ad78df98-3c37-5d08-b506-bfd4b4ce27b6
-- title:
--   Twisted Places: l Star mul Den
-- statement:
--   The Twisted Places construction uses the l Star mul Den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L241-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L241-L244

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.lStar_mul_Den : lStar L * Den L = D.R.m * L.sc.b := by sorry
