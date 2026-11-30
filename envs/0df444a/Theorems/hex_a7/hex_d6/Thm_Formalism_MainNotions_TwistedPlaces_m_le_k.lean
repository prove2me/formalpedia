-- Prove2me | Theorems.hex_a7.hex_d6.Thm_Formalism_MainNotions_TwistedPlaces_m_le_k
-- name    : Formalism.MainNotions.TwistedPlaces.m_le_k
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:39:03.041127+00:00
-- url     : https://prove2.me/theorems/a7d69c8e-1266-517c-9eb9-a79ad92c94e7
-- title:
--   Twisted Places: m le k
-- statement:
--   The Twisted Places construction uses the m le k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L30-L31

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

theorem Formalism.MainNotions.TwistedPlaces.m_le_k : (D.R.m : ℝ) ≤ D.R.k := by sorry
