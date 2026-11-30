-- Prove2me | Theorems.hex_61.hex_26.Thm_PositivityTheory_HtPt_Weilreg_weil_regular
-- name    : PositivityTheory.HtPt.Weilreg.weil_regular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:25.753656+00:00
-- url     : https://prove2.me/theorems/6126a934-a92d-5976-9a11-21b33aaa165a
-- title:
--   Weilreg: weil regular
-- statement:
--   The Weilreg construction uses the weil regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Weilreg.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Weilreg.lean#L75-L76

import Definitions.hex_dc.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Weilfun
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_b7.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Weilreg
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_fc.hex_40.Thm_PositivityTheory_HtPt_Weilfun_weil_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilreg
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ : QFGroup R T} {S : Scheme.{0}}
  {G : Over S} [GrpObj G] {y : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left}

theorem PositivityTheory.HtPt.Weilreg.weil_regular : type_of% (weil_regular_of_fun @PositivityTheory.HtPt.Weilfun.weil_fun) := by sorry
