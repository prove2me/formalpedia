-- Prove2me | Theorems.hex_95.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_sum_exc
-- name    : Formalism.MainNotions.TwistedPlaces.sum_exc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:49:20.389296+00:00
-- url     : https://prove2.me/theorems/951249a5-0a2c-57d4-ba6d-b569e988e886
-- title:
--   Twisted Places: sum exc
-- statement:
--   The Twisted Places construction uses the sum exc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L611-L649
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L611-L649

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

theorem Formalism.MainNotions.TwistedPlaces.sum_exc (tb : Tab L) (hE : LargePrimeLengthVanishing L tb) (hX : ExceptionalPrimesBounded L tb) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l ∈ tb.exc ∧ lStar L < l) :
    ∑ l ∈ T, Real.log l * (bbB L C + lenB L C l) ≤ 1164000 * (C + 1) ^ 2 * Ub L C ^ 18 := by sorry
