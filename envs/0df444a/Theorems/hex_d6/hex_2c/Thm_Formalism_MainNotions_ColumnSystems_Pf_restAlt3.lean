-- Prove2me | Theorems.hex_d6.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_restAlt3
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restAlt3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:51:34.486266+00:00
-- url     : https://prove2.me/theorems/d62c5e31-7344-5560-a267-ec844b5aa05f
-- title:
--   Pf: rest Alt3
-- statement:
--   The Pf construction uses the rest Alt3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L630-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L630-L636

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}

theorem Formalism.MainNotions.ColumnSystems.Pf.restAlt3 (D : Formalism.BasicNotions.D7) : RemainderSegmentBoundThird D := by sorry
