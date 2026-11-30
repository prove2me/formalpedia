-- Prove2me | Theorems.hex_a8.hex_8d.Thm_P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:38:43.860735+00:00
-- url     : https://prove2.me/theorems/a88dba33-0d15-5ed5-8231-37c584683c44
-- title:
--   P2 M Formalism Main Notions Twisted Places S le b  3032aa856e1d: P2 M Formalism Main Notions Twisted Places S le b  3032aa856e1d
-- statement:
--   The P2 M Formalism Main Notions Twisted Places S le b  3032aa856e1d construction uses the P2 M Formalism Main Notions Twisted Places S le b  3032aa856e1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L129-L133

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d (P : ParameterChoice' D L) : L.Sc ≤ L.sc.b' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«S_le_b'» := P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d
