-- Prove2me | Theorems.hex_74.hex_b8.Thm_PositivityTheory_HtPt_Ca_bil_ad_sy
-- name    : PositivityTheory.HtPt.Ca.bil_ad_sy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:26:08.474163+00:00
-- url     : https://prove2.me/theorems/74b83387-2e63-4489-aaf3-4548dafaa67f
-- title:
--   Ca: bil ad sy
-- statement:
--   The Ca construction uses the bil ad sy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L120-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L120-L128

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]

theorem PositivityTheory.HtPt.Ca.bil_ad_sy (B : FB R d O) (a : O) : bil (B.ad a) 1 1 + (bil (B.ad (star a)) 1 1).transpose +
    (rho B a).transpose * bil B.sy 1 1 = bil B.sy 1 1 * rho B (star a) := by sorry
