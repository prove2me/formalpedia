-- Prove2me | Theorems.hex_56.hex_b5.Thm_Formalism_MainNotions_LemmaBAlt_column_height_horizontal_strip
-- name    : Formalism.MainNotions.LemmaBAlt.column_height_horizontal_strip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:15:04.883525+00:00
-- url     : https://prove2.me/theorems/56b5cfd3-0cbc-5195-b07c-7ed4d60c603c
-- title:
--   Lemma BAlt: column height horizontal strip
-- statement:
--   The Lemma BAlt construction uses the column height horizontal strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L691-L700
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L691-L700

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.column_height_horizontal_strip {nu mu : Fin n → ℤ} (hnu : Dominant nu) (hmu : Dominant mu) {b : ℕ} (hs : HStrip nu mu b)
    (c : ℤ) : colH mu c ≤ colH nu c + 1 := by sorry
