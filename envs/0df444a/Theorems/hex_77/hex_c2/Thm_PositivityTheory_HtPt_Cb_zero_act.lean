-- Prove2me | Theorems.hex_77.hex_c2.Thm_PositivityTheory_HtPt_Cb_zero_act
-- name    : PositivityTheory.HtPt.Cb.zero_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:17.25504+00:00
-- url     : https://prove2.me/theorems/77c2df17-66ed-5740-91fd-262ad05a5a94
-- title:
--   Cb: zero act
-- statement:
--   The Cb construction uses the zero act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L251-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L251-L252

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
variable {G : FGLaw R d} {O : Type} [CommRing O] (A : OAct O G)

theorem PositivityTheory.HtPt.Cb.zero_act {x : Pt R n d} (hx : Z x) : comp1 (A.act 0) x = 0 := by sorry
