-- Prove2me | Theorems.hex_8b.hex_75.Thm_Formalism_MainNotions_TwistedPlaces_R0_add_one_le_two_pow_div_Lw
-- name    : Formalism.MainNotions.TwistedPlaces.R0_add_one_le_two_pow_div_Lw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:10.023519+00:00
-- url     : https://prove2.me/theorems/8b759070-c9e0-5256-b3e2-1ac9ef999c94
-- title:
--   Twisted Places: R0 add one le two pow div Lw
-- statement:
--   The Twisted Places construction uses the R0 add one le two pow div Lw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L720-L732
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L720-L732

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
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL

theorem Formalism.MainNotions.TwistedPlaces.R0_add_one_le_two_pow_div_Lw : LevelStarExponents.R0 L + 1 ≤ ((2 ^ D.R.e : ℕ) : ℝ) / D.host.Lw := by sorry
