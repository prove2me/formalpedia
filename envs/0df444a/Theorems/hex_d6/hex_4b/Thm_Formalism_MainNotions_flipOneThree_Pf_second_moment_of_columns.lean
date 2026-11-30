-- Prove2me | Theorems.hex_d6.hex_4b.Thm_Formalism_MainNotions_flipOneThree_Pf_second_moment_of_columns
-- name    : Formalism.MainNotions.flipOneThree.Pf.second_moment_of_columns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:06:26.796156+00:00
-- url     : https://prove2.me/theorems/d64b864e-348e-5555-b2bb-3cc0cdb296fc
-- title:
--   Pf: second moment of columns
-- statement:
--   The Pf construction uses the second moment of columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L230-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L230-L233

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.second_moment_of_columns {K : Cst} {CH : ℝ} (hCH : K.TLP ≤ CH) {X : Dat} (B : Base K CH X) : 2 * X.ccl ≤ 8 * X.a := by sorry
