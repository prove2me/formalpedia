-- Prove2me | Theorems.hex_7a.hex_30.Thm_Formalism_MainNotions_Pf14_num_count
-- name    : Formalism.MainNotions.Pf14.num_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:09.416251+00:00
-- url     : https://prove2.me/theorems/7a30cc9f-ab3f-5b9d-8e2d-29fb4bc60037
-- title:
--   Pf14: num count
-- statement:
--   The Pf14 construction uses the num count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/NumericProductInequality.lean#L64-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/NumericProductInequality.lean#L64-L99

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

theorem Formalism.MainNotions.Pf14.num_count (C Cr r k Y a c0 : ℝ) (n : ℕ) (hCr : 0 < Cr) (hC5 : Cr + 1 ≤ C) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : 1 ≤ (n : ℝ)) (hY : 2 ≤ Y) (hc0 : 0 ≤ c0) (ha : 1 ≤ a) (ha2 : (n : ℝ) * k * c0 * Y ≤ a) :
    1 - C * n * r ^ 2 * k / Y ≤ (1 - Cr * n * r ^ 2 * k / Y) * (1 - k * c0 / a) ^ n := by sorry
