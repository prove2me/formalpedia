-- Prove2me | Theorems.hex_81.hex_e3.Thm_Formalism_MainNotions_TwistedPlaces_placeWeight_add_eta_le
-- name    : Formalism.MainNotions.TwistedPlaces.placeWeight_add_eta_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:00.251147+00:00
-- url     : https://prove2.me/theorems/81e38b71-06ca-5436-b97b-d1e675c50e5c
-- title:
--   Twisted Places: place Weight add eta le
-- statement:
--   The Twisted Places construction uses the place Weight add eta le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L184-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L184-L188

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
variable {D : D7}
variable (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.placeWeight_add_eta_le (P : ParameterChoice' D L) : wP L + eta₃ L ≤ 9 * L.sc.b' := by sorry
