-- Prove2me | Theorems.hex_57.hex_56.Thm_Formalism_MainNotions_TwistedPlaces_sum_rowc
-- name    : Formalism.MainNotions.TwistedPlaces.sum_rowc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:49:03.34077+00:00
-- url     : https://prove2.me/theorems/57565754-d9f3-443e-9a25-13966b5a2e09
-- title:
--   Twisted Places: sum rowc
-- statement:
--   The Twisted Places construction uses the sum rowc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1281-L1307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1281-L1307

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

theorem Formalism.MainNotions.TwistedPlaces.sum_rowc (T : Finset ℕ) (hT : ∀ l ∈ T, lA L ≤ l) :
    ∑ l ∈ T, 4 * D.R.f * C * D.R.r * hB L * (Real.log l / (l : ℝ) ^ 2) ≤
      64 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by sorry
