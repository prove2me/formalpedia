-- Prove2me | Theorems.hex_58.hex_1b.Thm_PositivityTheory_HtPt_Cb_Lz_mul
-- name    : PositivityTheory.HtPt.Cb.Lz_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:06.678992+00:00
-- url     : https://prove2.me/theorems/581b2e2d-29d1-5180-91ef-765dccbb56d1
-- title:
--   Cb: Lz mul
-- statement:
--   The Cb construction uses the Lz mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbAlpha.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbAlpha.lean#L21-L24

import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ}

theorem PositivityTheory.HtPt.Cb.Lz_mul (j : Fin d) (f g : PS R 2 d) : Lz j (f * g) =
    Lz j f * ev (n := 1) ![pt R d 0, 0] g + ev (n := 1) ![pt R d 0, 0] f * Lz j g := by sorry
