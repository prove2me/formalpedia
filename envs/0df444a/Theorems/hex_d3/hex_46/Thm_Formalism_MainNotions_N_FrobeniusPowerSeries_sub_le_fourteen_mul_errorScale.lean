-- Prove2me | Theorems.hex_d3.hex_46.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_sub_le_fourteen_mul_errorScale
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.sub_le_fourteen_mul_errorScale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:59.697558+00:00
-- url     : https://prove2.me/theorems/d3469921-0ec8-5ae8-9aad-ff732c69f67d
-- title:
--   Frobenius Power Series: sub le fourteen mul error Scale
-- statement:
--   The Frobenius Power Series construction uses the sub le fourteen mul error Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L255-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L255-L267

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.sub_le_fourteen_mul_errorScale (l : ℕ) (hl : 11 ≤ l) (b wm S η : ℕ) (hb : 1 ≤ b) (σ₁ E σ B w b₁ v : ℝ) (hB0 : 0 ≤ B)
    (hB : B ≤ ((b + η + S : ℕ) : ℝ)) (hσ₁ : σ₁ ≤ B / ((l : ℝ) - 1) + 1)
    (hE : E ≤ 8 * Sg l (b + η + S) wm S η) (hσ : σ ≤ 3 * Sg l (b + η + S) wm S η)
    (hv : (w + S - b₁) + B / l - B / (l : ℝ) ^ 2 - 2 - Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) ≤ v) :
    (σ₁ + E + σ + w + S - b₁) - v ≤ 14 * Sg l (b + η + S) wm S η := by sorry
