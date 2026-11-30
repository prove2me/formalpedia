-- Prove2me | Theorems.hex_73.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_lA_le
-- name    : Formalism.MainNotions.TwistedPlaces.lA_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:33.488697+00:00
-- url     : https://prove2.me/theorems/7312effd-5842-5a98-b3f0-9a1cff4eebb1
-- title:
--   Twisted Places: l A le
-- statement:
--   The Twisted Places construction uses the l A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L352-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L352-L373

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

theorem Formalism.MainNotions.TwistedPlaces.lA_le {C : ℝ} (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) :
    lA L ≤ L.sc.x ^ C * large₂ L * L.sc.x ^ L.sc.eps := by sorry
