-- Prove2me | Theorems.hex_91.hex_45.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_case2b
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.case2b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:34:46.426445+00:00
-- url     : https://prove2.me/theorems/9145cc06-f189-4777-882e-6dabc07f184b
-- title:
--   Frobenius Power Series: case2b
-- statement:
--   The Frobenius Power Series construction uses the case2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L105-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L105-L151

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.case2b (l : ℕ) (hl : 11 ≤ l) (b wm w S η b₀ : ℕ) (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (hw : w ≤ wm) (hw1 : 1 ≤ w) (hb₀ : b ≤ b₀) (hb₀' : b₀ ≤ b + η) (A : ℝ)
    (hA : A ≤ ((b₀ : ℝ) + S + η) / l + 2 * Sg l (b + η + S) wm S η) (hwA : (w : ℝ) ≤ A + η) :
    (w : ℝ) - ((b₀ : ℝ) + S) / l + 2 + Real.logb l w ≤ η + 5 * Sg l (b + η + S) wm S η - 1 ∧
    ∀ Cb : ℝ, 2 ≤ Cb → b₀ + S ≤ l * w →
      ¬ |(l : ℝ) * w - b| ≤
        Cb * ((l : ℝ) * η + (l : ℝ) * S + (b : ℝ) / l + w + (l : ℝ) * Real.logb l (2 * ((b + η + S : ℕ) : ℝ))) →
      (η : ℝ) < 4 * Sg l (b + η + S) wm S η := by sorry
