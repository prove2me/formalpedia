-- Prove2me | Theorems.hex_57.hex_db.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__eq_f706fd036177
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_b__eq_f706fd036177
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:39:03.217694+00:00
-- url     : https://prove2.me/theorems/57db3622-ba56-5a07-af43-4db412efb8ee
-- title:
--   P2 M Formalism Main Notions Twisted Places b  eq f706fd036177: P2 M Formalism Main Notions Twisted Places b  eq f706fd036177
-- statement:
--   The P2 M Formalism Main Notions Twisted Places b  eq f706fd036177 construction uses the P2 M Formalism Main Notions Twisted Places b  eq f706fd036177 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L96-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L96-L96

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_b__eq_f706fd036177 : L.sc.b' = L.sc.x * L.sc.b / L.sc.X' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«b'_eq» := P2M_Formalism_MainNotions_TwistedPlaces_b__eq_f706fd036177
