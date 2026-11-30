-- Prove2me | Theorems.hex_9f.hex_c9.Thm_Formalism_MainNotions_TwistedPlaces_n_eq_R_zero_mul_x_pow
-- name    : Formalism.MainNotions.TwistedPlaces.n_eq_R_zero_mul_x_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:39:06.182604+00:00
-- url     : https://prove2.me/theorems/9fc9c960-4ce9-5751-a506-305479a35aeb
-- title:
--   Twisted Places: n eq R zero mul x pow
-- statement:
--   The Twisted Places construction uses the n eq R zero mul x pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L663-L666
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L663-L666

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

theorem Formalism.MainNotions.TwistedPlaces.n_eq_R_zero_mul_x_pow : (D.R.n : ℝ) = LevelStarExponents.R0 L * L.sc.x ^ L.sc.eps := by sorry
