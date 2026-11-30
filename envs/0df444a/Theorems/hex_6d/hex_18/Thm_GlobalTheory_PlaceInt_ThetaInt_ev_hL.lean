-- Prove2me | Theorems.hex_6d.hex_18.Thm_GlobalTheory_PlaceInt_ThetaInt_ev_hL
-- name    : GlobalTheory.PlaceInt.ThetaInt.ev_hL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:59:20.391341+00:00
-- url     : https://prove2.me/theorems/6d182b01-6ab7-5f14-938a-044d4a93a431
-- title:
--   Theta Int: ev h L
-- statement:
--   The Theta Int construction uses the ev h L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L183-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L183-L191

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {h : PS K 2 d}
omit [Algebra ℚ K]

theorem GlobalTheory.PlaceInt.ThetaInt.ev_hL (h : PS K 2 d) (w : O) {n : ℕ} (a : Pt V n d) (ha : GP a) :
    ev ![mp K a] (B.hL K h w) = ev ![mp K a, mp K (comp1 (B.A.act w) a)] h := by sorry
