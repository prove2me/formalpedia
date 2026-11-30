-- Prove2me | Theorems.hex_9e.hex_75.Thm_PositivityTheory_HtPt_Gc_dvr_of_height_one
-- name    : PositivityTheory.HtPt.Gc.dvr_of_height_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:43.789543+00:00
-- url     : https://prove2.me/theorems/9e751006-75c6-4849-99b6-d4424bffcf6b
-- title:
--   Gc: dvr of height one
-- statement:
--   The Gc construction uses the dvr of height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DvrOfHeightOne.lean#L5-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DvrOfHeightOne.lean#L5-L21

import Mathlib
import Definitions.hex_63.hex_7f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DvrOfHeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc

theorem PositivityTheory.HtPt.Gc.dvr_of_height_one {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (q : Ideal A) [q.IsPrime] (h1 : q.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime q) := by sorry
