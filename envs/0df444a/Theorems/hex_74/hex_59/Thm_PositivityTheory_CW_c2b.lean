-- Prove2me | Theorems.hex_74.hex_59.Thm_PositivityTheory_CW_c2b
-- name    : PositivityTheory.CW.c2b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:33.372638+00:00
-- url     : https://prove2.me/theorems/74593127-4081-5ee0-85f4-e2fe554dfcb6
-- title:
--   CW: c2b
-- statement:
--   The CW construction uses the c2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionAdditive.lean#L25-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionAdditive.lean#L25-L49

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_16.hex_2e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_MatrixActionAdditive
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
open CasimirNonnegative

theorem PositivityTheory.CW.c2b : CardSubmodulesAndLinearEquivBounds := by sorry
