-- Prove2me | Theorems.hex_9c.hex_e6.Thm_PositivityTheory_HtPt_Cb_deriv_first_power_char_p
-- name    : PositivityTheory.HtPt.Cb.deriv_first_power_char_p
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:28.930286+00:00
-- url     : https://prove2.me/theorems/9ce6d7bd-56c8-562f-a877-ddb09c341dee
-- title:
--   Cb: deriv first power char p
-- statement:
--   The Cb construction uses the deriv first power char p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L167-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L167-L211

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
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
variable {R : Type} [CommRing R] {d m n : ℕ}
variable {O : Type} [CommRing O]
variable [StarRing O] (B : FB R d O)

theorem PositivityTheory.HtPt.Cb.deriv_first_power_char_p (p : ℕ) [CharP R p] (j : Fin d) : pderiv R ((0 : Fin 2), j) (pow1 B p) = 0 := by sorry
