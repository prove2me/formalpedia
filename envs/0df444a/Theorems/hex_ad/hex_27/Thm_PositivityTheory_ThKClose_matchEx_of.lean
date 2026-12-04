-- Prove2me | Theorems.hex_ad.hex_27.Thm_PositivityTheory_ThKClose_matchEx_of
-- name    : PositivityTheory.ThKClose.matchEx_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:10.710341+00:00
-- url     : https://prove2.me/theorems/ad27c33c-2f9d-543b-83b0-b3d50511701c
-- title:
--   Th KClose: match Ex of
-- statement:
--   The Th KClose construction uses the match Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/MatchEx.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/MatchEx.lean#L158-L161

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_IsLocallyConstantFinprodEvalV
import Definitions.hex_3d.hex_b3.Def_Development_WeilBound_ThetaLifts_WeilDomination_MatchEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKClose

theorem PositivityTheory.ThKClose.matchEx_of : GlobalTheory.ThK.KCoinv → GlobalTheory.ThK.MatchEx := by sorry
