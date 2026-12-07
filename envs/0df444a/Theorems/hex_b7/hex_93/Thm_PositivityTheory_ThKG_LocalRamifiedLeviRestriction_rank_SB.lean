-- Prove2me | Theorems.hex_b7.hex_93.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_rank_SB
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.rank_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:28.299843+00:00
-- url     : https://prove2.me/theorems/b79372b6-42fd-5fa6-8509-bd4ece4e49f1
-- title:
--   Local Ramified Levi Restriction: rank SB
-- statement:
--   The Local Ramified Levi Restriction construction uses the rank SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/SlopeTestRemainingChoices.lean#L146-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/SlopeTestRemainingChoices.lean#L146-L179

import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.rank_SB (V : Type) [TopologicalSpace V] [SecondCountableTopology V] [T2Space V] :
    Module.rank ℂ (GlobalTheory.WeilM.SB V) ≤ Cardinal.aleph0 := by sorry
