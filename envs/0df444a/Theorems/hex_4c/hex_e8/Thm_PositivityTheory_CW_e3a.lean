-- Prove2me | Theorems.hex_4c.hex_e8.Thm_PositivityTheory_CW_e3a
-- name    : PositivityTheory.CW.e3a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:42.922895+00:00
-- url     : https://prove2.me/theorems/4ce81fb0-8605-5477-9e29-1f6a28813efd
-- title:
--   CW: e3a
-- statement:
--   The CW construction uses the e3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionLinear.lean#L43-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionLinear.lean#L43-L82

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_31.hex_3e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_MatrixActionLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary IsKStableSub adjSign)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open CasimirNonnegativeSymmetric

theorem PositivityTheory.CW.e3a : CasimirPowerSurjectiveSymmetric := by sorry
