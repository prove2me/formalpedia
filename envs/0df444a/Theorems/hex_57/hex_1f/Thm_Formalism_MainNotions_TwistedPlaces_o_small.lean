-- Prove2me | Theorems.hex_57.hex_1f.Thm_Formalism_MainNotions_TwistedPlaces_o_small
-- name    : Formalism.MainNotions.TwistedPlaces.o_small
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:01.146041+00:00
-- url     : https://prove2.me/theorems/571f6e15-91b9-50e9-93ab-c0c2e30cbefd
-- title:
--   Twisted Places: o small
-- statement:
--   The Twisted Places construction uses the o small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L678-L703
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L678-L703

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

theorem Formalism.MainNotions.TwistedPlaces.o_small : (1 : ℝ) ≤ D.R.o ∧ 4 * (D.R.o : ℝ) ^ 2 ≤ L.sc.x ^ L.sc.eps := by sorry
