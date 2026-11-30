-- Prove2me | Theorems.hex_c4.hex_8b.Thm_Formalism_MainNotions_TwistedPlaces_wB_le
-- name    : Formalism.MainNotions.TwistedPlaces.wB_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:28.605539+00:00
-- url     : https://prove2.me/theorems/c48b0a24-358c-5300-9cc2-cbd578dde2d1
-- title:
--   Twisted Places: w B le
-- statement:
--   The Twisted Places construction uses the w B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L172-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L172-L182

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

theorem Formalism.MainNotions.TwistedPlaces.wB_le (P : ParameterChoice' D L) : wB L ≤ 3 * L.sc.b' + L.etaSz := by sorry
