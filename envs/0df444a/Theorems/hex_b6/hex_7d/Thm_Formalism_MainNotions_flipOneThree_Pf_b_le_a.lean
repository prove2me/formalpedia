-- Prove2me | Theorems.hex_b6.hex_7d.Thm_Formalism_MainNotions_flipOneThree_Pf_b_le_a
-- name    : Formalism.MainNotions.flipOneThree.Pf.b_le_a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:03:10.420604+00:00
-- url     : https://prove2.me/theorems/b67df691-98a0-5fc7-834e-8b6d75a0119b
-- title:
--   Pf: b le a
-- statement:
--   The Pf construction uses the b le a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L225-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L225-L228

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

theorem Formalism.MainNotions.flipOneThree.Pf.b_le_a {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) : X.b' ≤ X.a := by sorry
