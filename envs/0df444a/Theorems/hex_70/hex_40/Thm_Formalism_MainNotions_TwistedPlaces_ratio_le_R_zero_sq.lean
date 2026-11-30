-- Prove2me | Theorems.hex_70.hex_40.Thm_Formalism_MainNotions_TwistedPlaces_ratio_le_R_zero_sq
-- name    : Formalism.MainNotions.TwistedPlaces.ratio_le_R_zero_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:40.104295+00:00
-- url     : https://prove2.me/theorems/7040726e-023f-5c0a-bcba-5b7b657ee807
-- title:
--   Twisted Places: ratio le R zero sq
-- statement:
--   The Twisted Places construction uses the ratio le R zero sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L632-L637
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L632-L637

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

theorem Formalism.MainNotions.TwistedPlaces.ratio_le_R_zero_sq : (D.R.k : ℝ) / D.R.m ≤ LevelStarExponents.R0 L ^ 2 := by sorry
