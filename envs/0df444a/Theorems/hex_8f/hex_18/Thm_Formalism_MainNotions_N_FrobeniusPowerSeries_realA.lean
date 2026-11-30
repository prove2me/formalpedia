-- Prove2me | Theorems.hex_8f.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_realA
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.realA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:51:40.92638+00:00
-- url     : https://prove2.me/theorems/8f18423a-81db-4d15-bd74-3195c073d684
-- title:
--   Frobenius Power Series: real A
-- statement:
--   The Frobenius Power Series construction uses the real A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentBoundLevelIdeal.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentBoundLevelIdeal.lean#L90-L104

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_b4.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentBoundLevelIdeal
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
open PowerSeries

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.realA (L w' Bq hh lg wS : ℝ) (hL : 11 ≤ L) (hw' : 0 ≤ w') (hBq : 0 ≤ Bq) (hhh : 0 ≤ hh)
    (hlg : 0 ≤ lg) (hwS : w' / L ≤ wS) :
    (L / (L - 1)) * max 0 (w' - Bq + hh + 2 + lg) ≤ max 0 (w' - Bq + 16 / 5 * (hh + wS + lg + 1)) := by sorry
