-- Prove2me | Theorems.hex_60.hex_40.Thm_Formalism_MainNotions_TwistedPlaces_r_div_lA
-- name    : Formalism.MainNotions.TwistedPlaces.r_div_lA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:39:07.487332+00:00
-- url     : https://prove2.me/theorems/60402274-22b2-5bd2-93fb-5ca3c6be7ed2
-- title:
--   Twisted Places: r div l A
-- statement:
--   The Twisted Places construction uses the r div l A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L335-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L335-L350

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
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.r_div_lA : (D.R.r : ℝ) / lA L ≤ 2 * D.R.m / large₂ L := by sorry
