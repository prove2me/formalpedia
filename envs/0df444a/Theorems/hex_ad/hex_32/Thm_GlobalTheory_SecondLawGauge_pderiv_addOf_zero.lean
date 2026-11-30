-- Prove2me | Theorems.hex_ad.hex_32.Thm_GlobalTheory_SecondLawGauge_pderiv_addOf_zero
-- name    : GlobalTheory.SecondLawGauge.pderiv_addOf_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:05.767133+00:00
-- url     : https://prove2.me/theorems/ad32c41b-96f1-5e75-b199-bd56b0b81adf
-- title:
--   Second Law Gauge: pderiv add Of zero
-- statement:
--   The Second Law Gauge construction uses the pderiv add Of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/GermEvGermEvThreePoints.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/GermEvGermEvThreePoints.lean#L59-L64

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvGermEvThreePoints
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
open GlobalTheory GlobalTheory.SecondLawGauge
variable {k : Type} [CommRing k] {d : ℕ}

theorem GlobalTheory.SecondLawGauge.pderiv_addOf_zero {n : ℕ} (F : Fin d → PS k 2 d) (a b : Pt k n d) (ha : GP a) (hb : GP b)
    (v : Fin n × Fin d) (h1 : ∀ l, pderiv k v (a l) = 0) (h2 : ∀ l, pderiv k v (b l) = 0) (l : Fin d) :
    pderiv k v (addOf F a b l) = 0 := by sorry
