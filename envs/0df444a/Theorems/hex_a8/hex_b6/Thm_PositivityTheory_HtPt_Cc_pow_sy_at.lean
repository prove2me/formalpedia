-- Prove2me | Theorems.hex_a8.hex_b6.Thm_PositivityTheory_HtPt_Cc_pow_sy_at
-- name    : PositivityTheory.HtPt.Cc.pow_sy_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:02.285135+00:00
-- url     : https://prove2.me/theorems/a8b68eca-e671-5574-8afb-41b2af458e37
-- title:
--   Cc: pow sy at
-- statement:
--   The Cc construction uses the pow sy at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FirstPowerZeroAt.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FirstPowerZeroAt.lean#L11-L22

import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase
import Definitions.hex_36.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerZeroAt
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
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {l : ℕ}

theorem PositivityTheory.HtPt.Cc.pow_sy_at {x z : Pt R l d} (hx : Z x) (hz : Z z) (n : ℕ) :
    ev ![x, z] (pow2 B n) * ev ![x, z] B.sy ^ n =
      ev ![x, comp1 (B.A.act (n : O)) z] B.sy * ev ![z, x] (pow1 B n) := by sorry
