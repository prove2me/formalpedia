-- Prove2me | Theorems.hex_7e.hex_ab.Thm_P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:39:43.722133+00:00
-- url     : https://prove2.me/theorems/7eabb09d-7d06-5a35-a702-c6da0caed3a5
-- title:
--   P2 M Formalism Main Notions Twisted Places w   le b  06c138964c5a: P2 M Formalism Main Notions Twisted Places w   le b  06c138964c5a
-- statement:
--   The P2 M Formalism Main Notions Twisted Places w   le b  06c138964c5a construction uses the P2 M Formalism Main Notions Twisted Places w   le b  06c138964c5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L112-L117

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a : L.sc.w'' D.R.n ≤ L.sc.b' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«w''_le_b'» := P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a
