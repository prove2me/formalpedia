-- Prove2me | Theorems.hex_4d.hex_85.Thm_Formalism_MainNotions_flipOneThree_Pf_rband
-- name    : Formalism.MainNotions.flipOneThree.Pf.rband
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:02:45.454635+00:00
-- url     : https://prove2.me/theorems/4d85c41e-8f4b-5e9a-ab85-48273297f9cc
-- title:
--   Pf: rband
-- statement:
--   The Pf construction uses the rband property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoHundredLeRadius.lean#L98-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoHundredLeRadius.lean#L98-L120

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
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

theorem Formalism.MainNotions.flipOneThree.Pf.rband (ar a' b' de de' k x : ℝ) (hb : 0 < b') (hk : 0 < k) (hka : k ≤ ar) (ha : ar ≤ a') (ha1 : a' ≤ ar + 1)
    (hde0 : 0 ≤ de') (hde6 : de' < 1 / 6) (hde : de' + 1 / k ≤ de)
    (h : a' / b' * (1 - 2 * de') ≤ x ∧ x ≤ a' / b' * (1 + 2 * de')) :
    ar / b' * (1 - 2 * de) ≤ x ∧ x ≤ ar / b' * (1 + 2 * de) := by sorry
