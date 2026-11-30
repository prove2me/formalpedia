-- Prove2me | Theorems.hex_73.hex_aa.Thm_Formalism_MainNotions_TwistedPlaces_lA_lt_lStar
-- name    : Formalism.MainNotions.TwistedPlaces.lA_lt_lStar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:49:20.04334+00:00
-- url     : https://prove2.me/theorems/73aa3c92-81a0-5906-a374-64ece61244bd
-- title:
--   Twisted Places: l A lt l Star
-- statement:
--   The Twisted Places construction uses the l A lt l Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L281-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L281-L345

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

theorem Formalism.MainNotions.TwistedPlaces.lA_lt_lStar : lA L < lStar L := by sorry
