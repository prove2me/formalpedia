-- Prove2me | Theorems.hex_a9.hex_9f.Thm_Formalism_MainNotions_TwistedPlaces_card_exc_le
-- name    : Formalism.MainNotions.TwistedPlaces.card_exc_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:49:18.269752+00:00
-- url     : https://prove2.me/theorems/a99ff47f-0d94-50ab-9535-5272349a0055
-- title:
--   Twisted Places: card exc le
-- statement:
--   The Twisted Places construction uses the card exc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L576-L609
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L576-L609

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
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
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL

theorem Formalism.MainNotions.TwistedPlaces.card_exc_le (tb : Tab L) (hE : LargePrimeLengthVanishing L tb) : (tb.exc.card : ℝ) ≤ 388 * Ub L C ^ 8 := by sorry
