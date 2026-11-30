-- Prove2me | Theorems.hex_bd.hex_a2.Thm_Formalism_MainNotions_flipOneThree_Pf_letterWt_anti
-- name    : Formalism.MainNotions.flipOneThree.Pf.letterWt_anti
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:33:08.639711+00:00
-- url     : https://prove2.me/theorems/bda2d78e-4db1-5c85-a329-0db35ca5ab19
-- title:
--   Pf: letter Wt anti
-- statement:
--   The Pf construction uses the letter Wt anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoLatLeTwoSp.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoLatLeTwoSp.lean#L10-L24

import Definitions.hex_82.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DeltaPsiH
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b2.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoLatLeTwoSp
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.letterWt_anti (m d : ℕ) (b : Bool) : Antitone (letterWt m d b) := by sorry
