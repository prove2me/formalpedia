-- Prove2me | Theorems.hex_89.hex_7d.Thm_PositivityTheory_HtPt_Cc_act_zero_at
-- name    : PositivityTheory.HtPt.Cc.act_zero_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:26:40.209959+00:00
-- url     : https://prove2.me/theorems/897de645-fca5-5468-b4d6-bd249de2a4ca
-- title:
--   Cc: act zero at
-- statement:
--   The Cc construction uses the act zero at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcBase.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcBase.lean#L97-L99

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AddCharMemValuationSubring
import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {n : ℕ}

theorem PositivityTheory.HtPt.Cc.act_zero_at (x : Pt R n d) : comp1 (B.A.act ((0 : ℕ) : O)) x = 0 := by sorry
