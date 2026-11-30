-- Prove2me | Theorems.hex_81.hex_95.Thm_P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:38:41.674133+00:00
-- url     : https://prove2.me/theorems/8195f6d2-81e0-5ad7-bd59-97f81201a8f7
-- title:
--   P2 M Formalism Main Notions Twisted Places eta le b  834b4fac9864: P2 M Formalism Main Notions Twisted Places eta le b  834b4fac9864
-- statement:
--   The P2 M Formalism Main Notions Twisted Places eta le b  834b4fac9864 construction uses the P2 M Formalism Main Notions Twisted Places eta le b  834b4fac9864 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L119-L127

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864 (P : ParameterChoice' D L) : L.etaSz ≤ L.sc.b' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«eta_le_b'» := P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864
