-- Prove2me | Theorems.hex_d5.hex_5a.Thm_Formalism_MainNotions_TwistedPlaces_etaP_le
-- name    : Formalism.MainNotions.TwistedPlaces.etaP_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:38:48.660751+00:00
-- url     : https://prove2.me/theorems/d55ae808-8a50-55a5-aebe-2785835fd823
-- title:
--   Twisted Places: eta P le
-- statement:
--   The Twisted Places construction uses the eta P le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L139-L140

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

theorem Formalism.MainNotions.TwistedPlaces.etaP_le (P : ParameterChoice' D L) : eta₃ L ≤ 4 * L.etaSz := by sorry
