-- Prove2me | Theorems.hex_8a.hex_af.Thm_GlobalTheory_ChartTrans_axis_pderiv_comp
-- name    : GlobalTheory.ChartTrans.axis_pderiv_comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:06:00.106994+00:00
-- url     : https://prove2.me/theorems/8aaf3061-99a8-4836-9410-773ab29ade7c
-- title:
--   Chart Trans: axis pderiv comp
-- statement:
--   The Chart Trans construction uses the axis pderiv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/AxisPderivComp.lean#L90-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/AxisPderivComp.lean#L90-L118

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_ee.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AxisPderivComp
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartTrans
variable {k : Type} [CommRing k] {d : ℕ}

theorem GlobalTheory.ChartTrans.axis_pderiv_comp (φ : Pt k 1 d) (hφ : GP φ) (H : PS k 2 d) (i : Fin d) :
    ev (n := 1) ![pt k (n := 1) d 0, 0] (pderiv k ((1 : Fin 2), i)
      (ev ![comp1 φ (pt k (n := 2) d 0), comp1 φ (pt k (n := 2) d 1)] H)) =
    ∑ l, C (dLin φ l i) *
      ev ![φ] (ev (n := 1) ![pt k (n := 1) d 0, 0] (pderiv k ((1 : Fin 2), l) H)) := by sorry
