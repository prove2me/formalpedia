-- Prove2me | Theorems.hex_c2.hex_2e.Thm_Formalism_MainNotions_TwistedPlaces_sum_rowb
-- name    : Formalism.MainNotions.TwistedPlaces.sum_rowb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:39:41.973082+00:00
-- url     : https://prove2.me/theorems/c22e9926-ccef-5043-a62f-5f577b839024
-- title:
--   Twisted Places: sum rowb
-- statement:
--   The Twisted Places construction uses the sum rowb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1191-L1279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1191-L1279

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

theorem Formalism.MainNotions.TwistedPlaces.sum_rowb (T : Finset ℕ) (hT : ∀ l ∈ T, 5 ≤ l ∧ (l : ℝ) < lA L) :
    ∑ l ∈ T, 4 * D.R.f * C * D.R.r * (Real.log l * rowBr L l) ≤ 80 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by sorry
