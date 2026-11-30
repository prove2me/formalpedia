-- Prove2me | Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta
-- name    : Formalism.MainNotions.TwistedPlaces.t_le_eta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:38:40.636703+00:00
-- url     : https://prove2.me/theorems/b7d26259-a70b-542c-a9bb-946c922321f5
-- title:
--   Twisted Places: t le eta
-- statement:
--   The Twisted Places construction uses the t le eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L135-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L135-L135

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

theorem Formalism.MainNotions.TwistedPlaces.t_le_eta (P : ParameterChoice' D L) : (D.R.t : ℝ) ≤ L.etaSz := by sorry
