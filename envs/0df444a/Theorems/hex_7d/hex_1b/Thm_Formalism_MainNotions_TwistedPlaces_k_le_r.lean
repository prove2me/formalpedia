-- Prove2me | Theorems.hex_7d.hex_1b.Thm_Formalism_MainNotions_TwistedPlaces_k_le_r
-- name    : Formalism.MainNotions.TwistedPlaces.k_le_r
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:43:48.236128+00:00
-- url     : https://prove2.me/theorems/7d1b1877-2c4e-413e-8e72-e705d5571082
-- title:
--   Twisted Places: k le r
-- statement:
--   The Twisted Places construction uses the k le r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L50-L55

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
variable (D)

theorem Formalism.MainNotions.TwistedPlaces.k_le_r : (D.R.k : ℝ) ≤ D.R.r := by sorry
