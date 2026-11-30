-- Prove2me | Theorems.hex_5a.hex_b6.Thm_Formalism_MainNotions_flipOneThree_Pf_Nexp_le
-- name    : Formalism.MainNotions.flipOneThree.Pf.Nexp_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:57:24.085781+00:00
-- url     : https://prove2.me/theorems/5ab688b3-2105-5108-9e3c-0d796e178751
-- title:
--   Pf: Nexp le
-- statement:
--   The Pf construction uses the Nexp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensAbs.lean#L86-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensAbs.lean#L86-L106

import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_8e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFinalFacts
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_fd.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.Nexp_le (N Y La : ℝ) (hN : 2 ≤ N) (hY : 1 ≤ Y) (hLa : 8 * Real.log (N * Y) ≤ La) :
    N * Real.exp (-La / 3) ≤ 0.36 := by sorry
