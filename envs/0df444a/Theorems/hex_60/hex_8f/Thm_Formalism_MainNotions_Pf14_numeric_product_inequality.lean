-- Prove2me | Theorems.hex_60.hex_8f.Thm_Formalism_MainNotions_Pf14_numeric_product_inequality
-- name    : Formalism.MainNotions.Pf14.numeric_product_inequality
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:11.247586+00:00
-- url     : https://prove2.me/theorems/608f9ac8-0dd7-5bf6-abe6-2e4bea8e113f
-- title:
--   Pf14: numeric product inequality
-- statement:
--   The Pf14 construction uses the numeric product inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/NumericProductInequality.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/NumericProductInequality.lean#L9-L16

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.Pf14.numeric_product_inequality (A B u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu1 : u ≤ 1) (hu : 1 - B ≤ u) :
    1 - A - B ≤ (1 - A) * u := by sorry
